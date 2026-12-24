// SPDX-License-Identifier: MIT
//! The decoder of the Aeneas trial, with the face that the tests expect.

use lean_gz_stored::{Answer, Refusal, WORK_WORDS};
use rust_stored::State;

use crate::Calls;

/// One input on its way to being decoded, like the linked core's face.
pub(crate) struct Decoder<'a> {
    input: &'a [u8],
    output: &'a mut [u8],
    state: State,
    last: Option<Answer>,
}

impl<'a> Calls<'a> for Decoder<'a> {
    fn new(input: &'a [u8], output: &'a mut [u8], _work: &'a mut [u64; WORK_WORDS]) -> Self {
        let state = State {
            used: 0,
            written: 0,
            left: 0,
            last: false,
        };
        Self {
            input,
            output,
            state,
            last: None,
        }
    }

    fn decode(&mut self, limit: u64) -> Answer {
        if let Some(ended @ (Answer::Done { .. } | Answer::Refused(_))) = self.last {
            return ended;
        }
        let limit = usize::try_from(limit).unwrap_or(usize::MAX);
        let answer = match rust_stored::decode(self.input, self.output, limit, &mut self.state) {
            rust_stored::Answer::Done { consumed, written } => Answer::Done {
                consumed: consumed as u64,
                written: written as u64,
            },
            rust_stored::Answer::More { written } => Answer::More {
                written: written as u64,
            },
            rust_stored::Answer::Refused(why) => Answer::Refused(match why {
                rust_stored::Refusal::Truncated => Refusal::Truncated,
                rust_stored::Refusal::BadBlockType => Refusal::BadBlockType,
                rust_stored::Refusal::BadStoredLength => Refusal::BadStoredLength,
                rust_stored::Refusal::OutputFull => Refusal::OutputFull,
            }),
        };
        self.last = Some(answer);
        answer
    }
}
