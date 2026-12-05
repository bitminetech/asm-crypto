import Proofs.BlsFp12CyclotomicPow.ARMCopy
import Proofs.BlsFp12CyclotomicPow.MontgomeryOne

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Conjugate.ARM64 (pairTarget)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.Poly1305.ARM64 (run_append)

def zeroPair : Arm64.Instr := .stp .W64 .xzr .xzr (.PostIndex .x12 16#64)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem zero_pair (s : Arm64.State)
    (low : s.mem.canWrite (pairTarget s) 8 = true)
    (high : s.mem.canWrite (pairTarget s + 8#64) 8 = true) :
    let out := runDecoded [zeroPair] s
    out.mem = (s.mem.write64 (pairTarget s) 0#64).write64 (pairTarget s + 8#64) 0#64 ∧
    pairTarget out = pairTarget s + 16#64 ∧
    out.pc = s.pc + 4#64 ∧ out.status = s.status ∧ out.sp = s.sp := by
  simp (config := {decide := true}) [pairTarget, Arm64.State.readReg64, Arm64.RegFile.read] at low high
  simp (config := {decide := true}) [zeroPair, pairTarget, runDecoded, Arm64.execInstWithSvc,
    Arm64.execStp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.State.writeReg64,
    Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.writeSized, Arm64.Reg.x12,
    low, high]

structure Zeroed (s out : Arm64.State) (n : Nat) : Prop where
  memory : out.mem = writeWords s.mem (pairTarget s) (fun _ => 0#64) (2 * n)
  pc : out.pc = s.pc + BitVec.ofNat 64 (4 * n)
  target : pairTarget out = pairTarget s + BitVec.ofNat 64 (16 * n)
  live : out.status = s.status
  stack : out.sp = s.sp

set_option maxRecDepth 10000 in
theorem zero_prefix (s : Arm64.State) (n : Nat)
    (writable : ∀ i : Fin (2 * n), s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Zeroed s (runDecoded (List.replicate n zeroPair) s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [runDecoded], by simp [runDecoded], rfl, rfl⟩
  | succ n ih =>
    let mid := runDecoded (List.replicate n zeroPair) s
    have old := ih (fun i => writable ⟨i.val, by have := i.isLt; omega⟩)
    have lo : 8 * (2 * n) = 16 * n := by omega
    have hi : 8 * (2 * n + 1) = 16 * n + 8 := by omega
    have wl : mid.mem.canWrite (pairTarget mid) 8 = true := by
      rw [old.memory, old.target, ← lo, writeWords_canWrite]
      exact writable ⟨2 * n, by omega⟩
    have wh : mid.mem.canWrite (pairTarget mid + 8#64) 8 = true := by
      rw [old.memory, old.target, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi, writeWords_canWrite]
      exact writable ⟨2 * n + 1, by omega⟩
    obtain ⟨memory, dst, pc, live, stack⟩ := zero_pair mid wl wh
    simp only [List.replicate_succ', run_append]
    refine ⟨?_, ?_, ?_, live.trans old.live, stack.trans old.stack⟩
    · rw [memory, old.memory, old.target, ← lo]
      have width : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      have address : pairTarget s + BitVec.ofNat 64 (8 * (2 * n + 1)) =
          pairTarget s + BitVec.ofNat 64 (8 * (2 * n)) + 8#64 := by
        rw [hi, lo, BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [width, writeWords, writeWords, address]
    · rw [pc, old.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [dst, old.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.BlsFp12CyclotomicPow.ARM64
