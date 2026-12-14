import Proofs.Secp256k1ModPow.ARMCode
import Proofs.ARM64.ImportedOuterControl

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModAdd (Words B)
open Crypto.P256.ModAdd.ARM64 (readLimbs wordAt)

private theorem words_value (w : Words) :
    (w.high ++ w.midHigh ++ w.midLow ++ w.low).toNat = w.value := by
  repeat' rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq]
  simp only [Words.value, B, Nat.reducePow]
  omega

private theorem exponent_bit (w : Words) (bit : Fin 256) :
    (wordAt w (bit.val / 64)).getLsbD (bit.val % 64) = w.value.testBit bit.val := by
  rw [← words_value]
  change _ = (w.high ++ w.midHigh ++ w.midLow ++ w.low).getLsbD bit.val
  simp only [BitVec.getLsbD_append]
  by_cases one : bit.val < 64
  · have idx : bit.val / 64 = 0 := by omega
    have residue : bit.val % 64 = bit.val := Nat.mod_eq_of_lt one
    simp [one, idx, residue, wordAt]
  · by_cases two : bit.val < 128
    · have idx : bit.val / 64 = 1 := by omega
      have residue : bit.val % 64 = bit.val - 64 := by omega
      simp [one, show bit.val - 64 < 64 by omega, idx, residue, wordAt]
    · by_cases three : bit.val < 192
      · have idx : bit.val / 64 = 2 := by omega
        have residue : bit.val % 64 = bit.val - 64 - 64 := by omega
        simp [one, show ¬bit.val - 64 < 64 by omega, show bit.val - 64 - 64 < 64 by omega,
          idx, residue, wordAt]
      · have idx : bit.val / 64 = 3 := by have := bit.isLt; omega
        have residue : bit.val % 64 = bit.val - 64 - 64 - 64 := by have := bit.isLt; omega
        simp [one, show ¬bit.val - 64 < 64 by omega, show ¬bit.val - 64 - 64 < 64 by omega,
          idx, residue, wordAt]

def exponentAddr (s : Arm64.State) (bit : Fin 256) : BitVec 64 :=
  s.readReg64 .x20 + BitVec.ofNat 64 (8 * (bit.val / 64))

private theorem limb_at (m : Arm64.Memory) (p : BitVec 64) (bit : Fin 256) :
    m.read64 (p + BitVec.ofNat 64 (8 * (bit.val / 64))) = wordAt (readLimbs m p) (bit.val / 64) := by
  have index : bit.val / 64 ≤ 3 := by have := bit.isLt; omega
  interval_cases h : bit.val / 64 <;> simp [h, readLimbs, wordAt]

private theorem index_times_eight (bit : Fin 256) :
    ((BitVec.ofNat 64 bit.val >>> 6) <<< 3) = BitVec.ofNat 64 (8 * (bit.val / 64)) := by
  apply BitVec.eq_of_toNat_eq
  have bounded : bit.val < 2 ^ 64 := by have := bit.isLt; omega
  have reduce : bit.val % 18446744073709551616 = bit.val := Nat.mod_eq_of_lt bounded
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.mul_comm, reduce]

structure Inspected (s t : Arm64.State) (bit : Fin 256) : Prop where
  value : (t.readReg64 .x10).getLsbD 0 = (readLimbs s.mem (s.readReg64 .x20)).value.testBit bit.val
  pc : t.pc = s.pc + 12#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  status : t.status = s.status
  exponent : t.readReg64 .x20 = s.readReg64 .x20
  counter : t.readReg64 .x22 = s.readReg64 .x22
  destination : t.readReg64 .x19 = s.readReg64 .x19
  modulus : t.readReg64 .x21 = s.readReg64 .x21

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem inspect_effect (s : Arm64.State) (bit : Fin 256)
    (counter : s.readReg64 .x22 = BitVec.ofNat 64 bit.val)
    (read : s.mem.canRead (exponentAddr s bit) 8 = true) :
    Inspected s (runDecoded examineBit s) bit := by
  have bitBound : bit.val < 2 ^ 64 := by have := bit.isLt; omega
  have first : execute (.bitfield .W64 .UBFM .x9 .x22 6 63) s =
      (s.writeReg64 .x9 (BitVec.ofNat 64 bit.val >>> 6)).advancePC := by
    change (s.writeReg64 .x9 (s.readReg64 .x22 >>> 6)).advancePC = _
    rw [counter]
  let i := (s.writeReg64 .x9 (BitVec.ofNat 64 bit.val >>> 6)).advancePC
  have addr : (Arm64.evalAddrMode i (.RegOffset .x20 .x9 .UXTX 3)).1 = exponentAddr s bit := by
    change i.readReg64 .x20 + (i.readReg64 .x9 <<< 3) = _
    simp (config := {decide := true}) [i, exponentAddr, Arm64.Reg.x20, Arm64.Reg.x9,
      index_times_eight]
  have load : execute (.ldr .W64 .X64 false .x10 (.RegOffset .x20 .x9 .UXTX 3)) i =
      (i.writeReg64 .x10 (s.mem.read64 (exponentAddr s bit))).advancePC := by
    change (if !s.mem.canRead (Arm64.evalAddrMode i (.RegOffset .x20 .x9 .UXTX 3)).1 8 then
      i.setStatus (.Exception "permission fault") else
      (i.writeReg64 .x10 (s.mem.read64 (Arm64.evalAddrMode i (.RegOffset .x20 .x9 .UXTX 3)).1)).advancePC) = _
    rw [addr, read]
    rfl
  let j := (i.writeReg64 .x10 (s.mem.read64 (exponentAddr s bit))).advancePC
  have shift : execute (.dataProc2 .W64 .LSRV .x10 .x10 .x22) j =
      (j.writeReg64 .x10 (s.mem.read64 (exponentAddr s bit) >>> (bit.val % 64))).advancePC := by
    change (j.writeReg64 .x10 (j.readReg64 .x10 >>> ((j.readReg64 .x22).toNat % 64))).advancePC = _
    simp (config := {decide := true}) [j, i, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x22, counter,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt bitBound]
  change Inspected s (execute (.dataProc2 .W64 .LSRV .x10 .x10 .x22)
    (execute (.ldr .W64 .X64 false .x10 (.RegOffset .x20 .x9 .UXTX 3))
      (execute (.bitfield .W64 .UBFM .x9 .x22 6 63) s))) bit
  rw [first, load, shift]
  constructor
  · have result : ((j.writeReg64 .x10 (s.mem.read64 (exponentAddr s bit) >>> (bit.val % 64))).advancePC).readReg64
        .x10 = s.mem.read64 (exponentAddr s bit) >>> (bit.val % 64) := by
      simp (config := {decide := true}) [Arm64.Reg.x10]
    rw [result]
    simpa only [BitVec.getLsbD_ushiftRight, Nat.zero_add, exponentAddr, limb_at] using
      exponent_bit (readLimbs s.mem (s.readReg64 .x20)) bit
  all_goals simp (config := {decide := true}) [j, i, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x19,
    Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, BitVec.add_assoc]

theorem skip_effect (s : Arm64.State) (bit : Bool) (test : (s.readReg64 .x10).getLsbD 0 = bit) :
    execute skip s = if bit then s.advancePC else s.setPC (s.pc + 24#64) := by
  change (if (s.readReg64 .x10).getLsbD 0 == false then s.setPC (s.pc + 24#64) else s.advancePC) = _
  rw [test]
  cases bit <;> rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private theorem indexed_flags : ∀ i : Fin 256,
    Arm64.ConditionHolds .GE (Arm64.AddWithCarry64 (BitVec.ofNat 64 i.val) (~~~(1#64)) true).2 =
      decide (BitVec.ofNat 64 i.val ≠ 0#64) := by decide +kernel

private theorem decrement_flags (counter : BitVec 64) (range : counter.toNat < 256) :
    Arm64.ConditionHolds .GE (Arm64.AddWithCarry64 counter (~~~(1#64)) true).2 =
      decide (counter ≠ 0#64) := by
  simpa only [BitVec.ofNat_toNat] using indexed_flags ⟨counter.toNat, range⟩

structure Latched (s t : Arm64.State) : Prop where
  counter : t.readReg64 .x22 = s.readReg64 .x22 - 1#64
  pc : t.pc = if s.readReg64 .x22 = 0#64 then s.pc + 8#64 else s.pc - 80#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status
  destination : t.readReg64 .x19 = s.readReg64 .x19
  exponent : t.readReg64 .x20 = s.readReg64 .x20
  modulus : t.readReg64 .x21 = s.readReg64 .x21

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem latch_effect (s : Arm64.State) (range : (s.readReg64 .x22).toNat < 256) :
    Latched s (runDecoded latch s) := by
  let n := s.readReg64 .x22
  let flags := (Arm64.AddWithCarry64 n (~~~(1#64)) true).2
  let after := ((s.writeReg64 .x22 (n - 1#64)).setPState flags).advancePC
  have decreased : execute (.addSubImm .W64 .SUBS .x22 .x22 1 false) s = after := by
    change ((s.writeReg64 .x22 (Arm64.AddWithCarry64 n (~~~(1#64)) true).1).setPState flags).advancePC = _
    rw [addWithCarry64_sub]
  have condition : Arm64.ConditionHolds .GE after.pstate = decide (n ≠ 0#64) := decrement_flags n range
  have control : runDecoded latch s = if n = 0#64 then after.advancePC else after.setPC (after.pc + (-84#64)) := by
    change execute (.bCond .GE (-84#64)) (execute (.addSubImm .W64 .SUBS .x22 .x22 1 false) s) = _
    rw [decreased]
    change (if Arm64.ConditionHolds .GE after.pstate then after.setPC (after.pc + (-84#64))
      else after.advancePC) = _
    rw [condition]
    by_cases zero : n = 0#64 <;> simp only [zero, ne_eq, not_true_eq_false, not_false_eq_true,
      decide_false, decide_true, Bool.false_eq_true, if_false, if_true]
  have branchPC : (after.setPC (after.pc + (-84#64))).pc = s.pc - 80#64 := by
    change s.pc + 4#64 + (-84#64) = s.pc - 80#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have readAfter (r : Arm64.Reg) : after.readReg64 r = (s.writeReg64 .x22 (n - 1#64)).readReg64 r := by
    cases r <;> rfl
  have dst : after.readReg64 .x19 = s.readReg64 .x19 := by
    rw [readAfter]
    simp (config := {decide := true}) [Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22]
  have exp : after.readReg64 .x20 = s.readReg64 .x20 := by
    rw [readAfter]
    simp (config := {decide := true}) [Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22]
  have mod : after.readReg64 .x21 = s.readReg64 .x21 := by
    rw [readAfter]
    simp (config := {decide := true}) [Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22]
  have index : after.readReg64 .x22 = n - 1#64 := by
    rw [readAfter]
    simp (config := {decide := true}) [Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22]
  have nextPC : after.advancePC.pc = s.pc + 8#64 := by
    change s.pc + 4#64 + 4#64 = s.pc + 8#64
    rw [BitVec.add_assoc]
    rfl
  rw [control]
  change Latched s (if s.readReg64 .x22 = 0#64 then after.advancePC else after.setPC (after.pc + (-84#64)))
  split
  · have next : after.advancePC.pc =
        (if s.readReg64 .x22 = 0#64 then s.pc + 8#64 else s.pc - 80#64) :=
      nextPC.trans (if_pos (by assumption)).symm
    exact ⟨index, next, rfl, rfl, rfl, dst, exp, mod⟩
  · have next : (after.setPC (after.pc + (-84#64))).pc =
        (if s.readReg64 .x22 = 0#64 then s.pc + 8#64 else s.pc - 80#64) :=
      branchPC.trans (if_neg (by assumption)).symm
    refine ⟨?_, next, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [reg_set_pc]; exact index
    · rw [reg_set_pc]; exact dst
    · rw [reg_set_pc]; exact exp
    · rw [reg_set_pc]; exact mod

end Crypto.Secp256k1.ModPow.ARM64
