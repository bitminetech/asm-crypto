import Proofs.BlsKeyCacheFill.ARMCompareAll
import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.BlsFp12Conjugate.CopyMemory

namespace Crypto.BlsKeyCacheFill.ARM64
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word)

open Crypto.ARM64.Imported (runDecoded)

def copyPair : List Arm64.Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16), .stp .W64 .x9 .x10 (.PostIndex .x12 16)]

def pairSource (s : Arm64.State) : Word := s.readReg64 .x11
def pairTarget (s : Arm64.State) : Word := s.readReg64 .x12

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem copy_pair (s : Arm64.State)
    (readLow : s.mem.canRead (pairSource s) 8 = true)
    (readHigh : s.mem.canRead (pairSource s + 8#64) 8 = true)
    (writeLow : s.mem.canWrite (pairTarget s) 8 = true)
    (writeHigh : s.mem.canWrite (pairTarget s + 8#64) 8 = true) :
    let out := runDecoded copyPair s
    out.mem = (s.mem.write64 (pairTarget s) (s.mem.read64 (pairSource s))).write64
      (pairTarget s + 8#64) (s.mem.read64 (pairSource s + 8#64)) ∧
    pairSource out = pairSource s + 16#64 ∧ pairTarget out = pairTarget s + 16#64 ∧
    out.pc = s.pc + 8#64 ∧ out.status = s.status ∧ out.sp = s.sp ∧
    out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
    out.readReg64 .x21 = s.readReg64 .x21 ∧
    out.readReg64 .x22 = s.readReg64 .x22 ∧
    out.readReg64 .x23 = s.readReg64 .x23 ∧
    out.readReg64 .x24 = s.readReg64 .x24 := by
  simp (config := {decide := true}) [pairSource, pairTarget, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.State.readReg64, Arm64.RegFile.read] at readLow readHigh writeLow writeHigh
  simp (config := {decide := true}) [copyPair, pairSource, pairTarget, runDecoded, Arm64.execInstWithSvc,
    Arm64.execStp, Arm64.execLdp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x19, Arm64.Reg.x20, BitVec.add_assoc,
    readLow, readHigh, writeLow, writeHigh]


open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite)

structure Copied (s out : Arm64.State) (n : Nat) : Prop where
  memory : out.mem = copyWords s.mem (pairTarget s) (pairSource s) (2 * n)
  pc : out.pc = s.pc + BitVec.ofNat 64 (8 * n)
  source : pairSource out = pairSource s + BitVec.ofNat 64 (16 * n)
  target : pairTarget out = pairTarget s + BitVec.ofNat 64 (16 * n)
  live : out.status = s.status
  stack : out.sp = s.sp
  dstSaved : out.readReg64 .x19 = s.readReg64 .x19
  srcSaved : out.readReg64 .x20 = s.readReg64 .x20
  keepx21 : out.readReg64 .x21 = s.readReg64 .x21
  keepx22 : out.readReg64 .x22 = s.readReg64 .x22
  keepx23 : out.readReg64 .x23 = s.readReg64 .x23
  keepx24 : out.readReg64 .x24 = s.readReg64 .x24

set_option maxRecDepth 10000 in
theorem copy_prefix {size : Nat} (s : Arm64.State)
    (d : (copiedRegion (pairTarget s) size).Valid) (r : (copiedRegion (pairSource s) size).Valid)
    (shares : pairTarget s = pairSource s ∨
      (copiedRegion (pairTarget s) size).Disjoint (copiedRegion (pairSource s) size))
    (readable : ∀ i : Fin size, s.mem.canRead (pairSource s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writable : ∀ i : Fin size, s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (fits : 2 * n ≤ size) :
    Copied s (runDecoded (List.replicate n copyPair).flatten s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [runDecoded], by simp [runDecoded], by simp [runDecoded], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let mid := runDecoded (List.replicate n copyPair).flatten s
    have old := ih (by omega)
    have lo : 8 * (2 * n) = 16 * n := by omega
    have hi : 8 * (2 * n + 1) = 16 * n + 8 := by omega
    have fitLow : 2 * n < size := by omega
    have fitHigh : 2 * n + 1 < size := by omega
    have rl : mid.mem.canRead (pairSource mid) 8 = true := by
      rw [old.memory, old.source, ← lo]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2 * n, fitLow⟩)
    have rh : mid.mem.canRead (pairSource mid + 8#64) 8 = true := by
      rw [old.memory, old.source, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2 * n + 1, fitHigh⟩)
    have wl : mid.mem.canWrite (pairTarget mid) 8 = true := by
      rw [old.memory, old.target, ← lo, copyWords, writeWords_canWrite]
      exact writable ⟨2 * n, fitLow⟩
    have wh : mid.mem.canWrite (pairTarget mid + 8#64) 8 = true := by
      rw [old.memory, old.target, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi, copyWords, writeWords_canWrite]
      exact writable ⟨2 * n + 1, fitHigh⟩
    obtain ⟨memory, src, dst, pc, live, stack, dstSaved, srcSaved, kx21, kx22, kx23, kx24⟩ := copy_pair mid rl rh wl wh
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, run_append]
    refine ⟨?_, ?_, ?_, ?_, live.trans old.live, stack.trans old.stack,
      dstSaved.trans old.dstSaved, srcSaved.trans old.srcSaved,
      kx21.trans old.keepx21, kx22.trans old.keepx22, kx23.trans old.keepx23, kx24.trans old.keepx24⟩
    · rw [memory, old.memory, old.source, old.target, ← lo]
      have low := source_word s.mem (pairTarget s) (pairSource s) (2 * n) (2 * n) size d r shares
        (Nat.le_refl _) fitLow
      have high := source_word s.mem (pairTarget s) (pairSource s) (2 * n) (2 * n + 1) size d r shares
        (by omega) fitHigh
      rw [← lo] at hi
      rw [hi, BitVec.ofNat_add, ← BitVec.add_assoc] at high
      rw [low, high]
      simp only [copyWords, writeWords]
      have address (a : Word) : a + BitVec.ofNat 64 (8 * (2 * n + 1)) =
          a + BitVec.ofNat 64 (8 * (2 * n)) + 8#64 := by
        rw [hi, BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [← address (pairTarget s), ← address (pairSource s)]
      rfl
    · rw [pc, old.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [src, old.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [dst, old.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.BlsKeyCacheFill.ARM64
