import Proofs.KzgChallenge.ARMCode
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State Reg)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_outside)

def commitmentWord (s : State) (i : Nat) : BitVec 64 :=
  s.mem.read64 (s.readReg64 .x21 + BitVec.ofNat 64 (8 * i))

structure CommitmentGrants (s : State) : Prop where
  read : ∀ i : Fin 6, s.mem.canRead (s.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  write : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x10 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  separated : ∀ i : Fin 48, 48 ≤
    (s.readReg64 .x21 + BitVec.ofNat 64 i.val - s.readReg64 .x10).toNat

theorem commitment_load_stable (s : State) (rights : CommitmentGrants s) (n : Nat) (fit : n ≤ 6)
    (i : Fin 6) :
    (writeWords s.mem (s.readReg64 .x10) (commitmentWord s) n).read64
      (s.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) = commitmentWord s i.val := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply writeWords_outside
  apply Nat.le_trans (by omega : 8 * n ≤ 48)
  exact rights.separated ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

private def pairCode (offset : BitVec 64) : List Arm64.Instr :=
  [.ldp .W64 false .x13 .x14 (.Offset .x21 offset),
   .stp .W64 .x13 .x14 (.Offset .x10 offset)]

private def copyPair (s : State) (offset : BitVec 64) : State :=
  let src := s.readReg64 .x21 + offset
  let dst := s.readReg64 .x10 + offset
  let low := s.mem.read64 src
  let high := s.mem.read64 (src + 8#64)
  let data := s.setMem ((s.mem.write64 dst low).write64 (dst + 8#64) high)
  let regs := (data.writeReg64 .x13 low).writeReg64 .x14 high
  regs.setPC (s.pc + 8#64)

set_option maxRecDepth 8192 in
private theorem pair_effect (s : State) (off : BitVec 64)
    (readLow : s.mem.canRead (s.readReg64 .x21 + off) 8 = true)
    (readHigh : s.mem.canRead (s.readReg64 .x21 + off + 8#64) 8 = true)
    (writeLow : s.mem.canWrite (s.readReg64 .x10 + off) 8 = true)
    (writeHigh : s.mem.canWrite (s.readReg64 .x10 + off + 8#64) 8 = true) :
    runDecoded (pairCode off) s = copyPair s off := by
  simp (config := {decide := true}) [Arm64.Reg.x21, Arm64.Reg.x10, Arm64.State.readReg64,
    Arm64.RegFile.read, BitVec.add_assoc] at readLow readHigh writeLow writeHigh
  simp (config := {decide := true}) [pairCode, copyPair, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdp, Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.readSized,
    Arm64.Memory.writeSized, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x10, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x21,
    readLow, readHigh, writeLow, writeHigh, BitVec.add_assoc]

private theorem pair_other (s : State) (off : BitVec 64) (r : Reg) (lo : r ≠ .x13) (hi : r ≠ .x14) :
    (copyPair s off).readReg64 r = s.readReg64 r := by
  cases r <;> simp_all [copyPair, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.setMem, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x13, Arm64.Reg.x14]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem commitment_effect (s : State) (rights : CommitmentGrants s) :
    let out := runDecoded copyCommitment s
    out.pc = s.pc + 24#64 ∧
      out.mem = writeWords s.mem (s.readReg64 .x10) (commitmentWord s) 6 ∧
      out.sp = s.sp ∧ out.status = s.status ∧
      ∀ r : Reg, r ≠ .x13 → r ≠ .x14 → out.readReg64 r = s.readReg64 r := by
  let a := copyPair s 0#64
  let b := copyPair a 16#64
  have aMemory : a.mem = writeWords s.mem (s.readReg64 .x10) (commitmentWord s) 2 := by
    simp [a, copyPair, commitmentWord, writeWords]
  have word (n : Nat) (i : Fin 6) :=
    Crypto.HMACSHA256.ARM64.writeWords_canRead s.mem (s.readReg64 .x10) (commitmentWord s) n
      (s.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 (rights.read i)
  have full2 : runDecoded (pairCode 16#64) a = b := by
    apply pair_effect
    · change a.mem.canRead (s.readReg64 .x21 + 16#64) 8 = true
      rw [aMemory]
      exact word 2 2
    · rw [BitVec.add_assoc]
      change a.mem.canRead (s.readReg64 .x21 + 24#64) 8 = true
      rw [aMemory]
      exact word 2 3
    · change a.mem.canWrite (s.readReg64 .x10 + 16#64) 8 = true
      rw [aMemory, Crypto.HMACSHA256.ARM64.writeWords_canWrite]
      exact rights.write 2
    · rw [BitVec.add_assoc]
      change a.mem.canWrite (s.readReg64 .x10 + 24#64) 8 = true
      rw [aMemory, Crypto.HMACSHA256.ARM64.writeWords_canWrite]
      exact rights.write 3
  have bMemory : b.mem = writeWords s.mem (s.readReg64 .x10) (commitmentWord s) 4 := by
    change (a.mem.write64 (s.readReg64 .x10 + 16#64)
        (a.mem.read64 (s.readReg64 .x21 + 16#64))).write64 (s.readReg64 .x10 + 16#64 + 8#64)
        (a.mem.read64 (s.readReg64 .x21 + 16#64 + 8#64)) = _
    simp only [BitVec.add_assoc, show 16#64 + 8#64 = 24#64 by decide]
    have prevLow : a.mem.read64 (s.readReg64 .x21 + 16#64) = commitmentWord s 2 := by
      rw [aMemory]
      exact commitment_load_stable s rights 2 (by decide) 2
    have prevHigh : a.mem.read64 (s.readReg64 .x21 + 24#64) = commitmentWord s 3 := by
      rw [aMemory]
      exact commitment_load_stable s rights 2 (by decide) 3
    rw [prevLow, prevHigh, aMemory]
    rfl
  have full3 : runDecoded (pairCode 32#64) b = copyPair b 32#64 := by
    apply pair_effect
    · change b.mem.canRead (s.readReg64 .x21 + 32#64) 8 = true
      rw [bMemory]
      exact word 4 4
    · rw [BitVec.add_assoc]
      change b.mem.canRead (s.readReg64 .x21 + 40#64) 8 = true
      rw [bMemory]
      exact word 4 5
    · change b.mem.canWrite (s.readReg64 .x10 + 32#64) 8 = true
      rw [bMemory, Crypto.HMACSHA256.ARM64.writeWords_canWrite]
      exact rights.write 4
    · rw [BitVec.add_assoc]
      change b.mem.canWrite (s.readReg64 .x10 + 40#64) 8 = true
      rw [bMemory, Crypto.HMACSHA256.ARM64.writeWords_canWrite]
      exact rights.write 5
  have full1 : runDecoded (pairCode 0#64) s = a := by
    apply pair_effect
    · exact rights.read 0
    · simpa using rights.read 1
    · exact rights.write 0
    · simpa using rights.write 1
  have decoded : runDecoded copyCommitment s = runDecoded (pairCode 32#64)
      (runDecoded (pairCode 16#64) (runDecoded (pairCode 0#64) s)) := rfl
  dsimp only
  rw [decoded, full1, full2, full3]
  have readLo : b.mem.read64 (s.readReg64 .x21 + 32#64) = commitmentWord s 4 := by
    rw [bMemory]
    exact commitment_load_stable s rights 4 (by decide) 4
  have readHi : b.mem.read64 (s.readReg64 .x21 + 40#64) = commitmentWord s 5 := by
    rw [bMemory]
    exact commitment_load_stable s rights 4 (by decide) 5
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · change s.pc + 8#64 + 8#64 + 8#64 = _
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · change (b.mem.write64 (s.readReg64 .x10 + 32#64) (b.mem.read64 (s.readReg64 .x21 + 32#64))).write64
      (s.readReg64 .x10 + 32#64 + 8#64) (b.mem.read64 (s.readReg64 .x21 + 32#64 + 8#64)) = _
    simp only [BitVec.add_assoc, show 32#64 + 8#64 = 40#64 by decide]
    rw [readLo, readHi, bMemory]
    rfl
  · intro r lo hi
    exact (pair_other b 32#64 r lo hi).trans
      ((pair_other a 16#64 r lo hi).trans (pair_other s 0#64 r lo hi))

end Crypto.Kzg.Challenge.ARM64
