import Proofs.KzgBitReversal.ARM64ExchangeBytes

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.KzgCellIndices.ARM64 (run_append)

def visitCode {bits : Nat} (stride : Nat) (i : Index bits) : List Arm64.Instr :=
  indexPair ++ if i.val < (reversed bits i).val then
    addresses ++ exchangeCode (stride / 16)
  else []

def arenaGrants (base : Word) (bits stride : Nat) (m : Arm64.Memory) : Prop :=
  ∀ (i : Index bits) j, j < stride / 8 →
    WordAccess m (base + BitVec.ofNat 64 (i.val * stride + 8 * j))

structure VisitResult {bits : Nat} (stride : Nat) (i : Index bits) (s out : Arm64.State) : Prop where
  entries : entries (stride := stride) (s.readReg64 .x0) out.mem.read8 =
    visit i (entries (stride := stride) (s.readReg64 .x0) s.mem.read8)
  pc : out.pc = s.pc + 60
  grants : arenaGrants (s.readReg64 .x0) bits stride s.mem →
    arenaGrants (s.readReg64 .x0) bits stride out.mem
  live : out.status = s.status
  stack : out.sp = s.sp
  base : out.readReg64 .x0 = s.readReg64 .x0
  length : out.readReg64 .x1 = s.readReg64 .x1
  strideReg : out.readReg64 .x2 = s.readReg64 .x2
  shift : out.readReg64 .x9 = s.readReg64 .x9
  index : out.readReg64 .x10 = s.readReg64 .x10
  link : out.readReg64 .lr = s.readReg64 .lr

theorem stride_bound (bits stride : Nat) (positive : 0 < bits)
    (fits : 2 ^ bits * stride ≤ 2 ^ 64) : stride < 2 ^ 64 := by
  have two : 2 ^ 1 ≤ 2 ^ bits := Nat.pow_le_pow_right (by decide : 0 < 2) positive
  have product := (Nat.mul_le_mul_right stride two).trans fits
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem visit_effect {bits stride : Nat} (s : Arm64.State) (i : Index bits)
    (bitsPositive : 0 < bits) (bitsFit : bits < 64)
    (positive : 0 < stride) (multiple : stride % 16 = 0)
    (fits : 2 ^ bits * stride ≤ 2 ^ 64)
    (counter : s.readReg64 .x10 = BitVec.ofNat 64 i.val)
    (shift : s.readReg64 .x9 = BitVec.ofNat 64 (64 - bits))
    (size : s.readReg64 .x2 = BitVec.ofNat 64 stride)
    (allowed : arenaGrants (s.readReg64 .x0) bits stride s.mem) :
    VisitResult stride i s (runDecoded (visitCode stride i) s) := by
  have strideFit := stride_bound bits stride bitsPositive fits
  let checked := runDecoded indexPair s
  obtain ⟨rev, pcCheck, memCheck, liveCheck, stackCheck, baseCheck, nCheck, sizeCheck, shiftCheck,
    indexCheck, linkCheck⟩ := index_effect s bits bitsPositive bitsFit i counter shift
  by_cases swaps : i.val < (reversed bits i).val
  · let positioned := runDecoded addresses checked
    let out := runDecoded (exchangeCode (stride / 16)) positioned
    obtain ⟨left, right, count, posPC, posMemory, posLive, posStack, posBase,
      posN, posSize, posShift, posIndex, posLink⟩ := addresses_effect checked
    have left' : positioned.readReg64 .x12 =
        s.readReg64 .x0 + BitVec.ofNat 64 (i.val * stride) := by
      rw [left, baseCheck, indexCheck, counter, sizeCheck, size, BitVec.ofNat_mul]
    have right' : positioned.readReg64 .x13 =
        s.readReg64 .x0 + BitVec.ofNat 64 ((reversed bits i).val * stride) := by
      rw [right, baseCheck, rev, sizeCheck, size, BitVec.ofNat_mul]
    have count' : positioned.readReg64 .x14 = BitVec.ofNat 64 (16 * (stride / 16)) := by
      rw [count, sizeCheck, size, show 16 * (stride / 16) = stride by omega]
    have data : grantPairs positioned (stride / 16) := by
      intro j within
      rw [left', right', posMemory, memCheck, BitVec.add_assoc, BitVec.add_assoc,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact ⟨allowed i j (by omega), allowed (reversed bits i) j (by omega)⟩
    have exchanged := exchange_loop (stride / 16) positioned (by omega) count' data
    have mem : out.mem = exchangeMemory (stride / 16) s.mem
        (s.readReg64 .x0 + BitVec.ofNat 64 (i.val * stride))
        (s.readReg64 .x0 + BitVec.ofNat 64 ((reversed bits i).val * stride)) := by
      rw [exchanged.memory, posMemory, memCheck, left', right']
    have different : i ≠ reversed bits i := fun he => (Nat.ne_of_lt swaps) (congrArg Fin.val he)
    have still : 0 < stride / 16 := by omega
    rw [visitCode, if_pos swaps, run_append, run_append]
    refine ⟨?_, ?_, ?_, exchanged.running.trans (posLive.trans liveCheck),
      exchanged.stack.trans (posStack.trans stackCheck), exchanged.base.trans (posBase.trans baseCheck),
      exchanged.length.trans (posN.trans nCheck), exchanged.stride.trans (posSize.trans sizeCheck),
      exchanged.shift.trans (posShift.trans shiftCheck), exchanged.index.trans (posIndex.trans indexCheck),
      exchanged.link.trans (posLink.trans linkCheck)⟩
    · funext row byte
      have byteIn : 0 ≤ byte.val ∧ byte.val < 0 + 16 * (stride / 16) := by have := byte.isLt; omega
      have readByte := exchange_memory_byte (s.readReg64 .x0) s.mem fits i (reversed bits i)
        different (stride / 16) 0 (by omega) row byte
      simp only [Nat.add_zero, if_pos byteIn] at readByte
      change out.mem.read8 (address (s.readReg64 .x0) row byte) = _
      rw [mem]
      simpa only [entries, visit, if_pos swaps, swap, ite_apply, Nat.add_zero, if_pos byteIn] using readByte
    · rw [exchanged.pc, posPC, pcCheck, if_pos swaps, if_neg (Nat.ne_of_gt still), BitVec.add_assoc,
        BitVec.add_assoc]
      rfl
    · intro previous row j inside
      rw [show (runDecoded (exchangeCode (stride / 16)) positioned).mem = _ from mem]
      exact exchange_memory_preserves_grant (previous row j inside) _ _ _
  · rw [visitCode, if_neg swaps, List.append_nil]
    exact ⟨by simp [memCheck, visit, swaps], by simpa only [if_neg swaps] using pcCheck,
      fun before => by rwa [memCheck], liveCheck, stackCheck, baseCheck, nCheck,
      sizeCheck, shiftCheck, indexCheck, linkCheck⟩

end Crypto.KzgBitReversal.ARM64
