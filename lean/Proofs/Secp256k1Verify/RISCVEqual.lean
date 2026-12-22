import Proofs.Secp256k1Verify.RISCVPost
import Proofs.Secp256k1Verify.RISCVTransfer

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.Baseline (BorrowScope Authority CallAccess)
open Crypto.RISCV64 (CPU MemorySchedule BorrowAgreement memoryEvent)
open Crypto.HMACSHA256.RISCV64
open PointAdd.RISCV64 (fieldCode fieldImage)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
attribute [local irreducible] expected tested framed

variable {base}

def SailCall.Returns (c : SailCall base) (out : CPU) : Prop :=
  Published base c.cpu out

def SailCall.Execution (c : SailCall base) (env : c.Environment) (events : List (List Crypto.RISCV64.Access)) (out : CPU) : Prop :=
  (∃ serial, VerifyPath base c.cpu events serial ∧ VerifyResult c.cpu serial) ∧
    c.SailExecution env events out ∧
    c.Returns out ∧ events.length ≤ stepBound ∧
    ∀ e ∈ events, ∀ b ∈ e, CallAccess (borrowScope base c.cpu) (memoryEvent b)

theorem SailCall.realize (c : SailCall base) (env : c.Environment) {t events}
    (p : VerifyPath base c.cpu events t) (result : VerifyResult c.cpu t) :
    ∃ out, c.Execution env events out := by
  obtain ⟨actual,steps,agreement,_,safe⟩ :=
    p.interleave c.text c.grants env.schedule 0 (BorrowAgreement.refl _ _)
  have platform := (p.system_frame c.loaded).2
  have sail := c.to_sail env steps safe
  exact ⟨actual,⟨t,p,result⟩,sail,c.invocation.publish_result result platform agreement,p.bounded.2,safe⟩

theorem SailCall.paired (c d : SailCall base) (left : c.Environment) (right : d.Environment)
    (same : PublicCall c.cpu d.cpu) :
    ∃ u v ev, c.Execution left ev u ∧ d.Execution right ev v := by
  obtain ⟨u,v,ev,p,q⟩ := c.invocation.paired d.invocation same
  obtain ⟨a,one⟩ := c.realize left p p.result
  obtain ⟨b,two⟩ := d.realize right q q.result
  exact ⟨a,b,ev,one,two⟩

noncomputable def specification : BorrowedNative where
  State := CPU
  Event := List Crypto.RISCV64.Access
  Call := SailCall
  Environment := SailCall.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => borrowScope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env tick state := env.event tick state
  permittedEnvironment env tick state := env.permitted tick state
  result := SailCall.Returns
  stepBound := fun _ => stepBound
  scheduled := SailCall.Execution
  costed := fun c env _ events out cost => c.Execution env events out ∧ cost = events.length
  samePublic := fun c d => PublicCall c.cpu d.cpu

namespace secp256k1_verify

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    change SailCall base at c
    have same : PublicCall c.cpu c.cpu := by constructor <;> rfl
    obtain ⟨out,_,events,proof,_⟩ := c.paired c env env same
    refine ⟨out,events,proof,proof.2.2.2.1,proof.2.2.1,?_⟩
    intro event seen access hit
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp hit
    exact proof.2.2.2.2 event seen b h
  · intro base c d left right same _
    change SailCall base at c d
    obtain ⟨u,v,ev,h,g⟩ := c.paired d left right same
    exact ⟨u,v,ev,ev.length,⟨h,rfl⟩,g,rfl⟩
  · intro base c env profile events out cost run
    exact run.1

end secp256k1_verify
end Crypto.Secp256k1.Verify.RISCV64
