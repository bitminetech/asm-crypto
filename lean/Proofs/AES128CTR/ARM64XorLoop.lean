import Proofs.AES128CTR.ARM64Xor
import Proofs.ChaCha20.ARM64XorLoop

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (address_reconstruct canRead_write8 canRead_write64)
open Crypto.ChaCha20 (XorWrites atByte atByte_add)
open Crypto.ChaCha20.ARM64 (CopyWidth)

def copySource (s : Arm64.State) := s.readReg64 .x20
def copyStream (s : Arm64.State) := s.readReg64 .x10
def copyTarget (s : Arm64.State) := s.readReg64 .x21

structure CtrCopyAccess (w : CopyWidth) (n : Nat) (s : Arm64.State) : Prop where
  enough : w.bytes * n ≤ (s.readReg64 .x9).toNat
  readable : ∀ i < n, s.mem.canRead (atByte (copySource s) (w.bytes * i)) w.bytes = true
  streamReadable : ∀ i < n, s.mem.canRead (atByte (copyStream s) (w.bytes * i)) w.bytes = true
  writable : ∀ i < n, s.mem.canWrite (atByte (copyTarget s) (w.bytes * i)) w.bytes = true
  separateSource : ∀ i < w.bytes * n, ∀ j < w.bytes * n, atByte (copySource s) i ≠ atByte (copyTarget s) j
  separateStream : ∀ i < w.bytes * n, ∀ j < w.bytes * n, atByte (copyStream s) i ≠ atByte (copyTarget s) j

def runCopy (w : CopyWidth) : Nat → Arm64.State → Arm64.State
  | 0, s => s
  | n + 1, s => runCopy w n (runCopyStep w s)

private theorem copied_read (w : CopyWidth) (m : Arm64.Memory) (src ks dst p : BitVec 64) (n : Nat)
    (allowed : m.canRead p n = true) : (w.resultMemory m src ks dst).canRead p n = true := by
  cases w
  · exact canRead_write8 _ _ _ _ _ allowed
  · exact canRead_write64 _ _ _ _ _ allowed

private theorem copied_write (w : CopyWidth) (m : Arm64.Memory) (src ks dst p : BitVec 64) (n : Nat) :
    (w.resultMemory m src ks dst).canWrite p n = m.canWrite p n := by
  cases w <;> simp [CopyWidth.resultMemory, CopyWidth.memoryWidth, Arm64.Memory.writeSized]

private theorem apart (p q : BitVec 64) (n : Nat) (separate : ∀ j < n, p ≠ atByte q j) :
    n ≤ (p - q).toNat := by
  by_contra! overlap
  exact separate _ overlap (address_reconstruct q p).symm

attribute [local irreducible] runCopyStep

theorem copy_step_access (w : CopyWidth) (n : Nat) (s : Arm64.State) (access : CtrCopyAccess w (n + 1) s) :
    XorGrants w s ∧ w.bytes ≤ (s.readReg64 .x9).toNat ∧
      ((runCopyStep w s).readReg64 .x9).toNat = (s.readReg64 .x9).toNat - w.bytes ∧
      CtrCopyAccess w n (runCopyStep w s) := by
  let next := runCopyStep w s
  have total := access.enough
  rw [Nat.mul_succ] at total
  have stride : w.bytes ≤ (s.readReg64 .x9).toNat := by omega
  have strideBound : w.bytes < 2 ^ 64 := by cases w <;> decide
  have wordGrants : XorGrants w s :=
    ⟨by simpa [atByte, copySource] using access.readable 0 (by omega),
      by simpa [atByte, copyStream] using access.streamReadable 0 (by omega),
      by simpa [atByte, copyTarget] using access.writable 0 (by omega)⟩
  obtain ⟨mem, source, stream, target, left, _⟩ :=
    copy_step_effect w s wordGrants stride
  change next.mem = w.resultMemory s.mem (copySource s) (copyStream s) (copyTarget s) at mem
  change copySource next = atByte (copySource s) w.bytes at source
  change copyStream next = atByte (copyStream s) w.bytes at stream
  change copyTarget next = atByte (copyTarget s) w.bytes at target
  have count : (next.readReg64 .x9).toNat = (s.readReg64 .x9).toNat - w.bytes := by
    change next.readReg64 .x9 = _ at left
    have fits : BitVec.ofNat 64 w.bytes ≤ s.readReg64 .x9 := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt strideBound]
      exact stride
    rw [left, BitVec.toNat_sub_of_le fits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt strideBound]
  have shifted (i : Nat) : w.bytes + w.bytes * i = w.bytes * (i + 1) := by
    rw [Nat.mul_succ, Nat.add_comm]
  have suffixAccess : CtrCopyAccess w n next := by
    refine ⟨by rw [count]; omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [source, atByte_add, shifted, mem]
      exact copied_read _ _ _ _ _ _ _ (access.readable (i + 1) (by omega))
    · intro i hi
      rw [stream, atByte_add, shifted, mem]
      exact copied_read _ _ _ _ _ _ _ (access.streamReadable (i + 1) (by omega))
    · intro i hi
      rw [target, atByte_add, shifted, mem, copied_write]
      exact access.writable (i + 1) (by omega)
    · intro i hi j hj
      rw [source, target, atByte_add, atByte_add]
      exact access.separateSource _ (by rw [Nat.mul_succ]; omega) _ (by rw [Nat.mul_succ]; omega)
    · intro i hi j hj
      rw [stream, target, atByte_add, atByte_add]
      exact access.separateStream _ (by rw [Nat.mul_succ]; omega) _ (by rw [Nat.mul_succ]; omega)
  exact ⟨wordGrants, stride, count, suffixAccess⟩

set_option maxRecDepth 4096 in
theorem copy_loop_effect (w : CopyWidth) (n : Nat) (s : Arm64.State) (access : CtrCopyAccess w n s) :
    let out := runCopy w n s
    XorWrites (copySource s) (copyStream s) (copyTarget s) (w.bytes * n) s.mem out.mem ∧
      copySource out = atByte (copySource s) (w.bytes * n) ∧ copyStream out = atByte (copyStream s) (w.bytes * n) ∧
      copyTarget out = atByte (copyTarget s) (w.bytes * n) ∧
      (out.readReg64 .x9).toNat = (s.readReg64 .x9).toNat - w.bytes * n ∧
      out.readReg64 .x22 = s.readReg64 .x22 ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc ∧
      (∀ p k, s.mem.canRead p k = true → out.mem.canRead p k = true) ∧
      (∀ p k, out.mem.canWrite p k = s.mem.canWrite p k) ∧ CopyRegisters s out := by
  induction n generalizing s with
  | zero =>
    refine ⟨⟨fun i falseBound => by simp at falseBound, fun _ _ => rfl⟩, ?_⟩
    simp [runCopy, atByte, CopyRegisters.refl]
  | succ n ih =>
    let next := runCopyStep w s
    have total := access.enough
    rw [Nat.mul_succ] at total
    obtain ⟨wordGrants, stride, count, suffixAccess⟩ := copy_step_access w n s access
    obtain ⟨mem, source, stream, target, _, remaining, sp, status, pc, frame⟩ :=
      copy_step_effect w s wordGrants stride
    change next.mem = w.resultMemory s.mem (copySource s) (copyStream s) (copyTarget s) at mem
    change copySource next = atByte (copySource s) w.bytes at source
    change copyStream next = atByte (copyStream s) w.bytes at stream
    change copyTarget next = atByte (copyTarget s) w.bytes at target
    have shifted (i : Nat) : w.bytes + w.bytes * i = w.bytes * (i + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]
    obtain ⟨tail, outSource, outStream, outTarget, outLeft, rest, outSP, outStatus, outPC, outRead, outWrite, outFrame⟩ :=
      ih next suffixAccess
    have head : XorWrites (copySource s) (copyStream s) (copyTarget s) w.bytes s.mem next.mem := by
      rw [mem]
      exact w.result _ _ _ _
    rw [source, stream, target] at tail
    have combined := head.append tail (by have fits := (s.readReg64 .x9).isLt; omega)
      (fun i hi => apart _ _ _ fun j hj =>
        access.separateSource _ (by rw [Nat.mul_succ]; omega) _ (by rw [Nat.mul_succ]; omega))
      (fun i hi => apart _ _ _ fun j hj =>
        access.separateStream _ (by rw [Nat.mul_succ]; omega) _ (by rw [Nat.mul_succ]; omega))
    refine ⟨by simpa only [shifted] using combined, ?_, ?_, ?_, ?_, rest.trans remaining,
      outSP.trans sp, outStatus.trans status, outPC.trans pc, ?_, ?_, frame.trans outFrame⟩
    · change copySource (runCopy w n next) = _
      rw [outSource, source, atByte_add, shifted]
    · change copyStream (runCopy w n next) = _
      rw [outStream, stream, atByte_add, shifted]
    · change copyTarget (runCopy w n next) = _
      rw [outTarget, target, atByte_add, shifted]
    · change ((runCopy w n next).readReg64 .x9).toNat = _
      rw [outLeft, count, Nat.mul_succ]
      omega
    · intro p k read
      apply outRead
      rw [mem]
      exact copied_read _ _ _ _ _ _ _ read
    · intro p k
      change (runCopy w n next).mem.canWrite p k = _
      rw [outWrite, mem, copied_write]

end Crypto.AES128CTR.ARM64
