import Proofs.BlsG2Compress.X86Complete
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG2Compress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun _ env events out => Scheduled env events out
  costed := fun _ env _ events out cost => Scheduled env events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace bls_g2_compress

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun p => p.1)
  · intro base c env
    obtain ⟨_,_,_,_,core,rest,bound,run,_⟩ := complete_pair c c ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨out,native,checked,accesses⟩ := realize c env run
    exact ⟨out,_,native,bound,checked,fun e hit ac member => (List.mem_singleton.mp member).symm ▸ accesses e hit⟩
  · intro base a b envA envB same _
    obtain ⟨_,_,_,_,core,rest,_,left,right⟩ := complete_pair a b same
    obtain ⟨outA,nativeA,_,_⟩ := realize a envA left
    obtain ⟨outB,nativeB,_,_⟩ := realize b envB right
    rw [← affine_trace_same a b same] at nativeB
    exact ⟨outA,outB,_,_,⟨nativeA,rfl⟩,⟨nativeB,rfl⟩⟩

#print axioms equal

end bls_g2_compress
end Crypto.BlsG2Compress.X86_64
