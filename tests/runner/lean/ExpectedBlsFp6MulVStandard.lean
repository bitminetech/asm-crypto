import Proofs.BlsFp6MulVStandardEqual

open Crypto.Baseline
open Crypto.BlsFp6MulVStandard

example : Stateless.Equal ARM64.specification.requirements := ARM64.bls_fp6_mul_v.equal
example : Stateless.Equal (X86_64.specification false).requirements := X86_64.bls_fp6_mul_v.baseline
example : Stateless.Equal (X86_64.specification true).requirements := X86_64.bls_fp6_mul_v.accelerated
example : Stateless.Equal RISCV64.specification.requirements := RISCV64.bls_fp6_mul_v.equal
