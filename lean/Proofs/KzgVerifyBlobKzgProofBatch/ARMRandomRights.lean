import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomSerial
import Proofs.KzgVerifyBlobKzgProof.ARMHardware
set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash
open Crypto.Baseline (BorrowScope Authority Address)
open Crypto.ARM64.SHA (Event ObservedSteps Footprint)
open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Arm64 (State)

variable {base : Address} {s t : State} {msg : Crypto.Reference.ByteList}
    {auth : Authority} {events : List Event} {sc : BorrowScope}

theorem Hash.rights (run : Hash base s t msg auth events) (g : ScopedPermissions sc s.mem) :
    ScopedPermissions sc t.mem ∧ Footprint sc.protected events ∧
      ∀ ev ∈ events, CallAccess sc (observedAccessEvent ev.observation) := by
  have h := run.observed
  have live := run.result.live
  have limits := h.directional_of_permissions live g.execute g.read g.write
  have allowed (ev : Event) (hit : ev ∈ events) : CallAccess sc (observedAccessEvent ev.observation) := by
    obtain ⟨code,data⟩ := limits ev hit
    refine ⟨?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩
    · rintro _ (⟨i,hi,rfl⟩|⟨a,ha,read,i,hi,rfl⟩)
      · exact code i hi
      · simpa only [read,Bool.false_eq_true,if_false] using data a ha i hi
    · rintro _ ⟨a,ha,write,i,hi,rfl⟩
      simpa only [write,if_true] using data a ha i hi
  have inside : Footprint sc.protected events := by
    intro ev member
    have own := allowed ev member
    refine ⟨fun i hi => own.1 _ (.inl ⟨i, hi, rfl⟩), ?_⟩
    intro a mem i hi
    cases kind : a.write
    · exact own.1 _ (.inr ⟨a, mem, kind, i, hi, rfl⟩)
    · exact .inr (own.2.1 _ ⟨a, mem, kind, i, hi, rfl⟩)
  exact ⟨g.transport (fun p => (Crypto.Kzg.Challenge.ARM64.Accelerated.grants h p).1),inside,allowed⟩

#print axioms Hash.rights
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash
