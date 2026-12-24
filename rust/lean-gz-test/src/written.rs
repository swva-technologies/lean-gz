// SPDX-License-Identifier: MIT
//! The same decoder written directly in safe Rust, with the same algorithm and the same state,
//! for comparing instruction counts. Nothing else may use it.

use lean_gz_stored::{Answer, Refusal, WORK_WORDS};

use crate::Calls;

/// Copies between two slices of one length.
type Copy = fn(&mut [u8], &[u8]);

/// Copies eight bytes at a time, then one at a time, as the core does.
fn by_words(to: &mut [u8], from: &[u8]) {
    let ((to, to_rest), (from, from_rest)) = (to.as_chunks_mut::<8>(), from.as_chunks::<8>());
    for (to, from) in to.iter_mut().zip(from) {
        *to = u64::from_le_bytes(*from).to_le_bytes();
    }
    for (to, from) in to_rest.iter_mut().zip(from_rest) {
        *to = *from;
    }
}

/// Copies with the library's own routine.
fn by_library(to: &mut [u8], from: &[u8]) {
    if to.len() == from.len() {
        to.copy_from_slice(from);
    }
}

/// Copies with the routine of the Aeneas trial, which is proved.
fn by_proved(to: &mut [u8], from: &[u8]) {
    rust_copy::copy(from, to, 0, 0, from.len());
}

/// One input on its way to being decoded, like the linked core's face.
pub(crate) struct Decoder<'a, const COPY: u8> {
    input: &'a [u8],
    output: &'a mut [u8],
    work: &'a mut [u64; WORK_WORDS],
    last: Option<Answer>,
}

impl<'a, const COPY: u8> Calls<'a> for Decoder<'a, COPY> {
    fn new(input: &'a [u8], output: &'a mut [u8], work: &'a mut [u64; WORK_WORDS]) -> Self {
        Self {
            input,
            output,
            work,
            last: None,
        }
    }

    fn decode(&mut self, limit: u64) -> Answer {
        let first = match self.last {
            None => true,
            Some(Answer::More { .. }) => false,
            Some(ended) => return ended,
        };
        let answer = decode::<COPY>(first, self.input, self.output, limit, self.work);
        self.last = Some(answer);
        answer
    }
}

/// Where the decoder is: the four words of the core's loop.
#[derive(Clone, Copy)]
struct State {
    used: usize,
    written: usize,
    left: usize,
    last: bool,
}

/// One call. It goes on from the work area unless it is the first for an input.
#[inline(never)]
fn decode<const COPY: u8>(
    first: bool,
    input: &[u8],
    output: &mut [u8],
    limit: u64,
    work: &mut [u64; WORK_WORDS],
) -> Answer {
    let copy: Copy = match COPY {
        0 => by_words,
        1 => by_library,
        _ => by_proved,
    };
    let mut state = State {
        used: 0,
        written: 0,
        left: 0,
        last: false,
    };
    if !first {
        let [_, used, written, left, last] = work.map(|word| usize::try_from(word).unwrap_or(0));
        state = State {
            used,
            written,
            left,
            last: last != 0,
        };
    }
    let room = output.len().saturating_sub(state.written);
    let more = usize::try_from(limit).map_or(room, |limit| limit.min(room));
    let stop = state.written.saturating_add(more);
    match blocks(&mut state, input, output, stop, copy) {
        Err(why) => Answer::Refused(why),
        Ok(ended) => {
            *work = [
                u64::from(!ended),
                state.used as u64,
                state.written as u64,
                state.left as u64,
                u64::from(state.last),
            ];
            let written = state.written as u64;
            if ended {
                let consumed = state.used as u64;
                Answer::Done { consumed, written }
            } else {
                Answer::More { written }
            }
        }
    }
}

/// Decodes up to `stop` bytes of output. Says whether the stream ended.
#[inline(always)]
fn blocks(
    state: &mut State,
    input: &[u8],
    output: &mut [u8],
    stop: usize,
    copy: Copy,
) -> Result<bool, Refusal> {
    loop {
        let count = state.left.min(stop.saturating_sub(state.written));
        let used = state.used.saturating_add(count);
        let written = state.written.saturating_add(count);
        let from = input.get(state.used..used).ok_or(Refusal::Truncated)?;
        let to = output
            .get_mut(state.written..written)
            .ok_or(Refusal::OutputFull)?;
        copy(to, from);
        state.used = used;
        state.written = written;
        state.left = state.left.saturating_sub(count);
        if state.left != 0 {
            return Ok(false);
        }
        if state.last {
            return Ok(true);
        }
        let (&header, rest) = input
            .get(used..)
            .and_then(<[u8]>::split_first)
            .ok_or(Refusal::Truncated)?;
        if (header >> 1) & 3 != 0 {
            return Err(Refusal::BadBlockType);
        }
        let (&[a, b, c, d], rest) = rest.split_first_chunk().ok_or(Refusal::Truncated)?;
        let length = u16::from_le_bytes([a, b]);
        if length != !u16::from_le_bytes([c, d]) {
            return Err(Refusal::BadStoredLength);
        }
        let length = usize::from(length);
        if rest.len() < length {
            return Err(Refusal::Truncated);
        }
        if output.len().saturating_sub(written) < length {
            return Err(Refusal::OutputFull);
        }
        state.used = used.saturating_add(5);
        state.left = length;
        state.last = header & 1 != 0;
    }
}
