import Proofs.Secp256k1ModPow.ARMInitial

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.P256.ModPow (round)

def cycle (s : Arm64.State) : Arm64.State := runDecoded latch (products s)

structure CycleResult (s out : Arm64.State) (bit : Fin 256) : Prop where
  ready : Ready out
  stack : out.sp = s.sp
  status : out.status = s.status
  result : out.readReg64 .x19 = s.readReg64 .x19
  exponent : out.readReg64 .x20 = s.readReg64 .x20
  table : out.readReg64 .x21 = s.readReg64 .x21
  stable : Updated s out
  pc : out.pc = if bit.val = 0 then s.pc + 88#64 else s.pc
  index : out.readReg64 .x22 = BitVec.ofNat 64 bit.val - 1#64
  value : accValue out = round (tableValue s) (baseValue s) (exponentValue s) bit.val (accValue s)

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem cycle_effect (s : Arm64.State) (bit : Fin 256) (initial : Ready s)
    (counter : s.readReg64 .x22 = BitVec.ofNat 64 bit.val) : CycleResult s (cycle s) bit := by
  let before := products s
  have done : CompletedProducts s before bit := products_effect s bit initial counter
  have idx : before.readReg64 .x22 = BitVec.ofNat 64 bit.val := done.regs.counter.trans counter
  have fit : bit.val < 2 ^ 64 := by have := bit.isLt; omega
  have countNat : (before.readReg64 .x22).toNat = bit.val := by
    rw [idx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  let out := runDecoded latch before
  have held : Latched before out := latch_effect before (countNat ▸ bit.isLt)
  have resources : SameResources before out := ⟨held.memory, held.stack, held.modulus, held.exponent⟩
  have stable : Updated s out := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [baseValue, held.memory, held.stack]; exact done.stable.base
    · simp only [exponentValue, held.memory, held.exponent]; exact done.stable.exponent
    · simp only [tableValue, held.memory, held.modulus]; exact done.stable.table
    · simp only [inverseValue, held.memory, held.modulus]; exact done.stable.inverse
    · intro p outside tmp
      rw [held.memory]
      exact done.stable.memory p outside tmp
  have zero : before.readReg64 .x22 = 0#64 ↔ bit.val = 0 := by
    rw [idx]
    constructor
    · intro eq
      have asNat := congrArg BitVec.toNat eq
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, BitVec.toNat_zero] using asNat
    · intro eq
      rw [eq]
  change CycleResult s out bit
  refine ⟨done.ready.transport resources, held.stack.trans done.regs.stack, held.status.trans done.regs.status,
    held.destination.trans done.regs.result, held.exponent.trans done.regs.exponent, held.modulus.trans done.regs.table,
    stable, ?_, ?_, ?_⟩
  · rw [held.pc, done.pc]
    by_cases empty : bit.val = 0
    · rw [if_pos (zero.mpr empty), if_pos empty, BitVec.add_assoc]
      rfl
    · rw [if_neg (fun e => empty (zero.mp e)), if_neg empty, BitVec.add_sub_cancel]
  · rw [held.counter, idx]
  · simp only [accValue, held.memory, held.stack]
    exact done.value

end Crypto.Secp256k1.ModPow.ARM64
