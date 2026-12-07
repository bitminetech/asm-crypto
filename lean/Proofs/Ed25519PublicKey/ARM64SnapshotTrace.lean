import Proofs.Ed25519PublicKey.ARM64SnapshotRead
import Proofs.Ed25519PublicKey.ARM64SnapshotCoordinateTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation dataAccesses instructionObservation runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Reference.SHA512Block (Word)

theorem snapshotPrefix_pc (s : Arm64.State) (src : Arm64.Reg) (offset : Nat)
    (operand : src = .x1 ∨ src = .x2) (grant : SnapshotSequenceGrant s src offset) :
    ∀ n ≤ 4, (snapshotPrefix s src offset n).pc = s.pc + BitVec.ofNat 64 (24 * n) := by
  intro n bound
  induction n with
  | zero => simp [snapshotPrefix]
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    have effect := snapshotCoordinate_effect (snapshotPrefix s src offset n) src (32 * n) (offset + 32 * n)
      operand (grant.each i)
    rw [snapshotPrefix, show (runDecoded (snapshotCoordinate src (32 * n) (offset + 32 * n))
      (snapshotPrefix s src offset n)).pc = _ from effect.pc, ih (by omega), BitVec.add_assoc,
      ← show BitVec.ofNat 64 24 = 24#64 from rfl, ← BitVec.ofNat_add]
    congr 2

set_option maxRecDepth 8192 in
theorem snapshotSequence_tracePublic {s t : Arm64.State} (src : Arm64.Reg) (offset : Nat)
    (operand : src = .x1 ∨ src = .x2)
    (left : SnapshotSequenceGrant s src offset) (right : SnapshotSequenceGrant t src offset)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (source : s.readReg64 src = t.readReg64 src)
    (target : s.readReg64 .x15 = t.readReg64 .x15) :
    ∀ n ≤ 4, let code := (List.range n).flatMap (fun j => snapshotCoordinate src (32 * j) (offset + 32 * j))
      decodedEvents code s = decodedEvents code t := by
  intro n bound
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    have stackS := snapshotPrefix_geometry s src offset operand left n (by omega)
    have stackT := snapshotPrefix_geometry t src offset operand right n (by omega)
    have pcS := snapshotPrefix_pc s src offset operand left n (by omega)
    have pcT := snapshotPrefix_pc t src offset operand right n (by omega)
    have srcS := snapshotPrefix_argument operand left src operand n (by omega)
    have srcT := snapshotPrefix_argument operand right src operand n (by omega)
    have tail := snapshotCoordinate_tracePublic src (32 * n) (offset + 32 * n) operand (left.each i) (right.each i)
      (pcS.trans ((congrArg (· + BitVec.ofNat 64 (24 * n)) pc).trans pcT.symm))
      (stackS.1.trans (sp.trans stackT.1.symm)) (srcS.trans (source.trans srcT.symm))
      (stackS.2.1.trans (target.trans stackT.2.1.symm))
    dsimp only
    rw [List.range_succ, List.flatMap_append, decodedEvents_append, decodedEvents_append,
      ← snapshotPrefix_code s, ← snapshotPrefix_code t]
    exact congrArg₂ List.append (ih (by omega)) tail

end Crypto.Ed25519.PublicKey.ARM64
