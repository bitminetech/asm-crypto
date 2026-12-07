import Proofs.Ed25519PublicKey.ARM64LinkedPointPath
import Proofs.Ed25519PublicKey.ARM64MulRoundGeometry
import Proofs.Ed25519PublicKey.ARM64LinkedGrantsCore

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)

attribute [local irreducible] pointWorked pointOperands

set_option maxRecDepth 8192 in
theorem pointReturnRead_fromEntry {op base s}
    (place : PointCorePlacement op base s)
    (native : PointCoreExecution op base s)
    (frame : SnapshotFrameGrant s)
    (left : SnapshotSequenceGrant (pointTarget op s) .x1 0)
    (right : op = .addition → SnapshotSequenceGrant (pointLeft op s) .x2 128)
    (read : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    PointReturnRead op s := by
  have worked : (pointWorked op s).sp = (pointOperands op s).sp := by
    unfold pointWorked
    exact (prefix_keeps place (pointCallList op).length (by omega)).1
  have restored : (pointWorked op s).sp + (coreLocals op).zeroExtend 64 = s.sp - 96#64 := by
    rw [worked, (pointOperands_geometry op s frame left right).1, BitVec.sub_add_cancel]
  refine ⟨?_, ?_⟩
  · rw [restored, frame.frameAligned]
    rfl
  · intro i
    rw [restored]
    obtain ⟨events, trace⟩ : LinkedPath s (pointWorked op s) := by
      unfold pointWorked
      exact native.linkedPrefix (pointCallList op).length (by omega)
    exact trace.keepsReadable _ _ (read i)

end Crypto.Ed25519.PublicKey.ARM64
