import Proofs.Secp256k1ModPow.RISCVPublicLoop

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations observations_append execute projectAll public_fragment)

def entryPublic : List Reg := [0, 2, 10, 11, 12, 13]

structure SamePublic {base : Addr} (a b : Invocation base) : Prop where
  arguments : PublicFlow entryPublic a.cpu b.cpu
  exponent : initialExponent a.cpu = initialExponent b.cpu
  returnAddress : a.cpu.reg 1 = b.cpu.reg 1

set_option maxRecDepth 16000 in
private theorem enter_public_cert : ((projectAll enter).bind fun ops => publicPath ops entryPublic).isSome = true := by
  decide +kernel

private theorem entry_public {s t : CPU} (same : PublicFlow entryPublic s t) :
    observations enter s = observations enter t := by
  obtain ⟨next, h⟩ := Option.isSome_iff_exists.mp enter_public_cert
  exact (public_fragment same h).1

def restorePrefix : List Op := leave.take (leave.length - 1)

private theorem leaf_return : leave = restorePrefix ++ [scalar .ret 2] := by decide +kernel

set_option maxRecDepth 16000 in
private theorem exit_public_cert :
    ((projectAll restorePrefix).bind fun ops => publicPath ops [2, 9]).isSome = true := by
  decide +kernel

private theorem exit_public {s t : CPU} (same : PublicFlow [2, 9] s t) :
    observations leave s = observations leave t := by
  obtain ⟨next, cert⟩ := Option.isSome_iff_exists.mp exit_public_cert
  have observed := public_fragment same cert
  rw [leaf_return, observations_append, observations_append, observed.1]
  change _ ++ [[Access.fetch (execute restorePrefix s).pc 2]] =
    _ ++ [[Access.fetch (execute restorePrefix t).pc 2]]
  rw [observed.2.pc]

attribute [local irreducible] Invocation.loopStart Invocation.loopEnd in
theorem Invocation.public_trace {base : Addr} {a b : Invocation base} (same : SamePublic a b) : a.trace = b.trace := by
  have stack : a.cpu.reg 2 = b.cpu.reg 2 := same.arguments.regs 2 (by decide)
  have output : a.cpu.reg 13 = b.cpu.reg 13 := same.arguments.regs 13 (by decide)
  have exponent : a.cpu.reg 11 = b.cpu.reg 11 := same.arguments.regs 11 (by decide)
  have tables : a.cpu.reg 12 = b.cpu.reg 12 := same.arguments.regs 12 (by decide)
  have pointers : PublicLoop a.loopStart b.loopStart := by
    refine ⟨a.loop_begin.trans b.loop_begin.symm, ?_, ?_, ?_,
      a.ready_exponent.trans (same.exponent.trans b.ready_exponent.symm)⟩
    · rw [a.ready_pointers.stack, b.ready_pointers.stack, a.opened_state.stack, b.opened_state.stack, stack]
    · rw [a.ready_pointers.exponent, b.ready_pointers.exponent, a.opened_state.exponent, b.opened_state.exponent, exponent]
    · rw [a.ready_pointers.table, b.ready_pointers.table, a.opened_state.table, b.opened_state.table, tables]
  have loops := loop_public (a.codeAligned .power) 256 a.loopStart b.loopStart (by decide) pointers
    (fun _ => a.loop_begin) (fun _ => a.entered.index) (fun _ => b.entered.index) a.ready_round b.ready_round
  have done : PublicFlow [2, 9] a.loopEnd b.loopEnd := by
    refine ⟨a.loop_pc.trans b.loop_pc.symm, ?_⟩
    intro reg seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · rw [a.loop_stack, b.loop_stack, stack]
    · exact a.loop_dest.trans (output.trans b.loop_dest.symm)
  simp only [Invocation.trace, entry_public same.arguments, loops, exit_public done]

end Crypto.Secp256k1.ModPow.RISCV64
