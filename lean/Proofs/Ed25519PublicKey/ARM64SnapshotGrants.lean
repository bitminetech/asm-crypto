import Proofs.Ed25519PublicKey.ARM64SnapshotSequence
import Proofs.Ed25519PublicKey.ARM64LinkedGrantsCore

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word)

private theorem snapshotForms (src : Arm64.Reg) (so dst : Nat) :
    (snapshotCoordinate src so dst).all linkedInstruction = true := by
  rfl

theorem snapshotKeepsReadable (s : Arm64.State) (src : Arm64.Reg) (offset n : Nat)
    (addr : Word) (bytes : Nat) (ready : s.mem.canRead addr bytes = true) :
    (snapshotPrefix s src offset n).mem.canRead addr bytes = true := by
  induction n with
  | zero => exact ready
  | succ n ih =>
    rw [snapshotPrefix]
    exact decoded_keepsReadable _ _ addr bytes (snapshotForms _ _ _) ih

theorem snapshotKeepsWritable (s : Arm64.State) (src : Arm64.Reg) (offset n : Nat)
    (addr : Word) (bytes : Nat) (ready : s.mem.canWrite addr bytes = true) :
    (snapshotPrefix s src offset n).mem.canWrite addr bytes = true := by
  induction n with
  | zero => exact ready
  | succ n ih =>
    rw [snapshotPrefix]
    exact decoded_keepsWritable _ _ addr bytes (snapshotForms _ _ _) ih

theorem snapshotSequence_grants (s : Arm64.State) (src : Arm64.Reg) (offset : Nat)
    (operand : src = .x1 ∨ src = .x2)
    (read : ∀ (i k : Fin 4), s.mem.canRead
      (snapshotSrc s src (32 * i.val) + BitVec.ofNat 64 (8 * k.val)) 8 = true)
    (write : ∀ (i k : Fin 4), s.mem.canWrite
      (snapshotDst s (offset + 32 * i.val) + BitVec.ofNat 64 (8 * k.val)) 8 = true) :
    SnapshotSequenceGrant s src offset := by
  have controls (n : Nat) (fits : n ≤ 4) :
      (snapshotPrefix s src offset n).readReg64 src = s.readReg64 src ∧
        (snapshotPrefix s src offset n).readReg64 .x15 = s.readReg64 .x15 := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      let i : Fin 4 := ⟨n, by omega⟩
      have earlier := ih (by omega)
      let t := snapshotPrefix s src offset n
      have r : snapshotSrc t src (32 * n) = snapshotSrc s src (32 * n) := by
        unfold snapshotSrc
        rw [earlier.1]
      have w : snapshotDst t (offset + 32 * n) = snapshotDst s (offset + 32 * n) := by
        unfold snapshotDst
        rw [earlier.2]
      have ready : CoordinateSnapshotGrant t src (32 * n) (offset + 32 * n) :=
        ⟨fun k => r.symm ▸ snapshotKeepsReadable s src offset n _ 8 (read i k),
         fun k => w.symm ▸ snapshotKeepsWritable s src offset n _ 8 (write i k)⟩
      have step := snapshotCoordinate_effect t src (32 * n) (offset + 32 * n) operand ready
      rw [snapshotPrefix]
      refine ⟨?_, step.localBase.trans earlier.2⟩
      rcases operand with rfl | rfl
      · exact step.left.trans earlier.1
      · exact step.right.trans earlier.1
  refine ⟨fun i => ⟨?_, ?_⟩⟩
  · intro k
    unfold snapshotSrc
    rw [(controls i.val (by have := i.isLt; omega)).1]
    exact snapshotKeepsReadable s src offset i.val _ 8 (read i k)
  · intro k
    unfold snapshotDst
    rw [(controls i.val (by have := i.isLt; omega)).2]
    exact snapshotKeepsWritable s src offset i.val _ 8 (write i k)

end Crypto.Ed25519.PublicKey.ARM64
