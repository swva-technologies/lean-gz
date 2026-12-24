// SPDX-License-Identifier: MIT
//! Prints what the copy gives, as `trial/lean/Answers.lean` does of the translation.

const SIZES: [u8; 8] = [0, 1, 7, 8, 9, 16, 17, 25];

fn mix(sum: u64, byte: u64) -> u64 {
    (sum ^ byte).wrapping_mul(0x100_0000_01b3)
}

fn numbers(n: u8) -> Vec<usize> {
    let mut all: Vec<usize> = (0..usize::from(n) + 3).collect();
    all.extend([1 << 63, usize::MAX - 7, usize::MAX]);
    all
}

fn main() {
    for n in SIZES {
        for c in SIZES {
            let input: Vec<u8> = (1..=n).collect();
            let output: Vec<u8> = (101..101 + c).collect();
            let (mut sum, mut cases) = (0, 0);
            for &from in &numbers(n) {
                for &to in &numbers(c) {
                    for &count in &numbers(n.min(c)) {
                        cases += 1;
                        let mut after = output.clone();
                        let good = rust_copy::copy(&input, &mut after, from, to, count);
                        sum = mix(sum, u64::from(good));
                        sum = after.iter().fold(sum, |sum, &byte| mix(sum, u64::from(byte)));
                    }
                }
            }
            println!("{n} {c}: {cases} cases, {sum}");
        }
    }
}
