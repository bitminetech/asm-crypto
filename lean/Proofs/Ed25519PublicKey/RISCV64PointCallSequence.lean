import Proofs.Ed25519PublicKey.RISCV64PointCallImages
import Mathlib.Tactic.IntervalCases
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall00Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall01Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall02Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall03Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall04Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall05Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall06Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall07Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall08Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall09Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall10Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall11Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall12Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall13Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall14Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall15Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall16Decode
import Proofs.Ed25519PublicKey.SailEd25519PointAddCall17Decode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall00Decode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall01Decode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall02Decode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall03Decode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall04Decode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall05Decode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall06Decode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall07Decode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall08Decode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall09Decode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall10Decode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall11Decode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall12Decode
import Proofs.Ed25519PublicKey.SailEd25519PointDoubleCall13Decode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (decodeChunk)

private theorem additionDecodes (i : Fin 18) (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < (fieldCallImage .addition i.val).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (fieldCallImage .addition i.val) m n := by
  obtain ⟨i, hi⟩ := i
  interval_cases i
  · apply ed25519pointaddcall00DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall00DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall01DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall01DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall02DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall02DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall03DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall03DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall04DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall04DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall05DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall05DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall06DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall06DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall07DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall07DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall08DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall08DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall09DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall09DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall10DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall10DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall11DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall11DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall12DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall12DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall13DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall13DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall14DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall14DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall15DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall15DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall16DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall16DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointaddcall17DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointaddcall17DecodeStartsComplete]
    exact List.mem_range.mpr bound
private theorem doublingDecodes (i : Fin 14) (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < (fieldCallImage .doubling i.val).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (fieldCallImage .doubling i.val) m n := by
  obtain ⟨i, hi⟩ := i
  interval_cases i
  · apply ed25519pointdoublecall00DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoublecall00DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointdoublecall01DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoublecall01DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointdoublecall02DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoublecall02DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointdoublecall03DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoublecall03DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointdoublecall04DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoublecall04DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointdoublecall05DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoublecall05DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointdoublecall06DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoublecall06DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointdoublecall07DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoublecall07DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointdoublecall08DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoublecall08DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointdoublecall09DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoublecall09DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointdoublecall10DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoublecall10DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointdoublecall11DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoublecall11DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointdoublecall12DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoublecall12DecodeStartsComplete]
    exact List.mem_range.mpr bound
  · apply ed25519pointdoublecall13DecodeAtStarts m profile
    rw [← Option.some.inj ed25519pointdoublecall13DecodeStartsComplete]
    exact List.mem_range.mpr bound

theorem fieldCall_decode (f : PointOperation) (i : Fin f.callCount)
    (m : Machine) (n : Nat) (profile : DecodeProfile m) (bound : n < (fieldCallImage f i.val).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (fieldCallImage f i.val) m n := by
  cases f
  · exact additionDecodes i m n profile bound
  · exact doublingDecodes i m n profile bound

def fieldCallsRun (f : PointOperation) (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => (f.callAt n).returned f (fieldCallsRun f s n)

structure FieldCallsPlacement (f : PointOperation) (s : CPU) where
  branches : ∀ i : Fin f.callCount, PointFieldPlacement f (f.callAt i.val) (fieldCallsRun f s i.val)

private theorem sequence_sail (f : PointOperation) (s : CPU) (placement : FieldCallsPlacement f s)
    (n : Nat) (bound : n ≤ f.callCount) : NativePhase s (fieldCallsRun f s n) := by
  induction n with
  | zero =>
    intro m _ view
    exact ⟨[], m, .nil _ _ _, view, fun _ _ => rfl⟩
  | succ n ih =>
    let i : Fin f.callCount := ⟨n, by omega⟩
    have checked := fieldCalls_checked f i
    have step := pointField_sail f (f.callAt i.val) (fieldCallsRun f s i.val)
      (placement.branches i) checked.1 checked.2 (fieldCall_decode f i)
    exact (ih (by omega)).trans step

theorem fieldCalls_sail (f : PointOperation) (s : CPU) (placement : FieldCallsPlacement f s) :
    NativePhase s (fieldCallsRun f s f.callCount) :=
  sequence_sail f s placement f.callCount (by omega)

set_option maxRecDepth 8192 in
theorem fieldCalls_borrowed (f : PointOperation) (s : CPU) (placement : FieldCallsPlacement f s)
    {scope : Crypto.Baseline.BorrowScope} (rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (fieldCallsRun f s f.callCount) := by
  have chain (n : Nat) (bound : n ≤ f.callCount) : BorrowedPhase scope.protected s (fieldCallsRun f s n) := by
    induction n with
    | zero => exact ⟨[], .nil _⟩
    | succ n ih =>
      let i : Fin f.callCount := ⟨n, by omega⟩
      have front := ih (by omega)
      have checked := fieldCalls_checked f i
      have step := pointField_borrowed f (f.callAt i.val) (fieldCallsRun f s i.val)
        (placement.branches i) checked.1 checked.2 (fieldCall_decode f i) (rights.preserved front.permissions)
      exact front.trans step
  exact chain f.callCount (Nat.le_refl _)

end Crypto.Ed25519.PublicKey.RISCV64
