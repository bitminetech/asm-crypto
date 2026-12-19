import Proofs.Secp256k1Verify.ARMPost
import Proofs.Secp256k1Verify.ARMSystem

namespace Crypto.Secp256k1.Verify.ARM64
open Crypto.Baseline (BorrowScope Authority CallAccess)
open Arm64 (State)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection SameCellsOn observedAccessEvent)
open Crypto.HMACSHA256.ARM64
open PointAdd.ARM64 (fieldCode)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
attribute [local irreducible] expected tested framed

variable {base}

abbrev Call.Environment (c : Call base) := BorrowEnvironment (borrowScope base c.cpu) (fun _ => True)

def Call.Returns (c : Call base) (out : Crypto.ARM64.CallFrame.State) : Prop :=
  Published base c.cpu out.cpu ∧ out.fpcr = c.fpcr

def Call.Execution (c : Call base) (env : c.Environment) (events : List Crypto.ARM64.Imported.InstructionObservation) (out : Crypto.ARM64.CallFrame.State) : Prop :=
  (∃ serial, VerifyPath base c.cpu events serial ∧ VerifyResult c.cpu serial) ∧
    Interleaved base env 0 c.cpu events out.cpu ∧
    c.Returns out ∧ events.length ≤ stepBound ∧
    ∀ e ∈ events, CallAccess (borrowScope base c.cpu) (observedAccessEvent e)

theorem Call.realize (c : Call base) (env : c.Environment) {t events}
    (p : VerifyPath base c.cpu events t) (result : VerifyResult c.cpu t) :
    ∃ out, c.Execution env events out := by
  obtain ⟨actual,steps,⟨regs,cells⟩,_,safe⟩ :=
    p.interleave c.grants env 0 c.cpu rfl (fun _ _ => rfl)
  have post := c.invocation.publish_result result p.system_frame regs cells
  exact ⟨⟨actual,c.fpcr⟩,⟨t,p,result⟩,steps,⟨post,rfl⟩,p.bounded.2,safe⟩

theorem Call.paired (c d : Call base) (left : c.Environment) (right : d.Environment)
    (same : PublicCall c.cpu d.cpu) :
    ∃ u v ev, c.Execution left ev u ∧ d.Execution right ev v := by
  obtain ⟨u,v,ev,p,q⟩ := c.invocation.paired d.invocation same
  obtain ⟨a,one⟩ := c.realize left p p.result
  obtain ⟨b,two⟩ := d.realize right q q.result
  exact ⟨a,b,ev,one,two⟩

noncomputable def specification : BorrowedNative where
  State := Crypto.ARM64.CallFrame.State
  Event := Crypto.ARM64.Imported.InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => borrowScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result := Call.Returns
  stepBound := fun _ => stepBound
  scheduled := Call.Execution
  costed := fun c env _ events out cost => c.Execution env events out ∧ cost = events.length
  samePublic := fun c d => PublicCall c.cpu d.cpu

namespace secp256k1_verify

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    change Call base at c
    have same : PublicCall c.cpu c.cpu := by constructor <;> rfl
    obtain ⟨out,_,events,proof,_⟩ := c.paired c env env same
    refine ⟨out,events,proof,proof.2.2.2.1,proof.2.2.1,?_⟩
    intro event seen access hit
    exact (List.mem_singleton.mp hit).symm ▸ proof.2.2.2.2 event seen
  · intro base c d left right same _
    change Call base at c d
    obtain ⟨u,v,ev,h,g⟩ := c.paired d left right same
    exact ⟨u,v,ev,ev.length,⟨h,rfl⟩,g,rfl⟩
  · intro base c env profile events out cost run
    exact run.1

end secp256k1_verify
end Crypto.Secp256k1.Verify.ARM64
