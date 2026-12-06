import Proofs.Ed25519PublicKey.ARM64PointResources
import Proofs.Ed25519PublicKey.ARM64PointMulOutput

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)

private theorem outputCoordinate_forms (i : Nat) :
    (mulOutputCoordinate i).all linkedInstruction = true := by rfl

private theorem copyPrefix_readable (s : Arm64.State) (n : Nat) (addr : Word)
    (grant : s.mem.canRead addr 8 = true) : (mulCopyPrefix s n).mem.canRead addr 8 = true := by
  induction n with
  | zero => rw [mulCopyPrefix, (preserveCopySetup s).2.2]; exact grant
  | succ n ih =>
    rw [mulCopyPrefix]
    exact decoded_keepsReadable _ _ _ 8 (outputCoordinate_forms n) ih

private theorem copyPrefix_writable (s : Arm64.State) (n : Nat) (addr : Word)
    (grant : s.mem.canWrite addr 8 = true) : (mulCopyPrefix s n).mem.canWrite addr 8 = true := by
  induction n with
  | zero => rw [mulCopyPrefix, (preserveCopySetup s).2.2]; exact grant
  | succ n ih =>
    rw [mulCopyPrefix]
    exact decoded_keepsWritable _ _ _ 8 (outputCoordinate_forms n) ih

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem mulCopy_fromGrants (s : Arm64.State)
    (read : ∀ i j : Fin 4, s.mem.canRead
      (s.sp + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * j.val)) 8 = true)
    (write : ∀ i j : Fin 4, s.mem.canWrite
      (mulDest s i.val + BitVec.ofNat 64 (8 * j.val)) 8 = true)
    (outside : ∀ i : Fin 4, ∀ j : Fin 128, 32 ≤ (s.sp + BitVec.ofNat 64 j.val - mulDest s i.val).toNat) :
    MulOutputCopyAccess s := by
  have next {n : Nat} (fits : n < 4)
      (source : (mulCopyPrefix s n).readReg64 .x15 = s.sp)
      (dest : (mulCopyPrefix s n).readReg64 .x19 = s.readReg64 .x19) :
      MulCopyCoordinateAccess (mulCopyPrefix s n) ⟨n, fits⟩ := by
    let i : Fin 4 := ⟨n, fits⟩
    refine ⟨?_, ?_⟩
    · intro j
      rw [mulSource, source]
      exact copyPrefix_readable s n _ (read i j)
    · intro j
      rw [mulDest, dest]
      exact copyPrefix_writable s n _ (write i j)
  have pointers (n : Nat) (fits : n ≤ 4) :
      (mulCopyPrefix s n).readReg64 .x15 = s.sp ∧ (mulCopyPrefix s n).readReg64 .x19 = s.readReg64 .x19 := by
    induction n with
    | zero => exact ⟨(preserveCopySetup s).1, (preserveCopySetup s).2.1⟩
    | succ n ih =>
      have prev := ih (by omega)
      let i : Fin 4 := ⟨n, by omega⟩
      have effect := mulOutputCoordinate_effect (mulCopyPrefix s n) i (next i.isLt prev.1 prev.2)
      rw [mulCopyPrefix]
      exact ⟨effect.source.trans prev.1, effect.dest.trans prev.2⟩
  exact ⟨fun i => next i.isLt (pointers i.val (by have := i.isLt; omega)).1
    (pointers i.val (by have := i.isLt; omega)).2, outside⟩

private theorem outputShape_stack (s : Arm64.State) : (mulCopyReady s).sp = s.sp := rfl

theorem mulCopy_stack (s : Arm64.State) (access : MulOutputCopyAccess s) (n : Nat) (fits : n ≤ 4) :
    (mulCopyPrefix s n).sp = s.sp := by
  induction n with
  | zero => exact outputShape_stack s
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    have step := mulOutputCoordinate_effect (mulCopyPrefix s n) i (access.coordinate i)
    rw [mulCopyPrefix]
    exact step.stack.trans (ih (by omega))

theorem mulOutputCopy_readable (s : Arm64.State) (addr : Word) (grant : s.mem.canRead addr 8 = true) :
    (runDecoded mulOutputCode s).mem.canRead addr 8 = true := by
  rw [mulOutput_shape]
  exact copyPrefix_readable s 4 addr grant

end Crypto.Ed25519.PublicKey.ARM64
