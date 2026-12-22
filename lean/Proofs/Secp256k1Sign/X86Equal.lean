import Proofs.Secp256k1Sign.X86Post

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.Baseline (BorrowScope Authority CallAccess)
open X86 Crypto.X86_64
open Crypto.HMACSHA256.X86_64
open PointAdd.X86_64 (fieldCode fieldImage)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
attribute [local irreducible] expected tested framed

variable {fast os base}

abbrev Call.Environment (c : Call fast os base) := Crypto.X86_64.Environment (borrowScope fast os base c.cpu)

noncomputable def instructionBudget (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) : Nat :=
  Classical.choose (uniform_instructions fast os base)

theorem SignPath.bounded {a s events t} (p : SignPath fast os base a s events t) :
    events.length ≤ instructionBudget fast os base :=
  Classical.choose_spec (uniform_instructions fast os base) p

def Call.Returns (c : Call fast os base) (out : Cpu) : Prop :=
  Published fast os base c.cpu out

def Call.Execution (c : Call fast os base) (env : c.Environment) (events : List Crypto.X86_64.Event) (out : Cpu) : Prop :=
  (∃ serial, SignPath fast os base c.authority c.cpu events serial ∧ SignResult c.cpu serial) ∧
    Interleaved fast os base c.authority env 0 c.cpu events out ∧
    c.Returns out ∧ events.length ≤ instructionBudget fast os base ∧
    ∀ e ∈ events, CallAccess (borrowScope fast os base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2)

theorem Call.realize (c : Call fast os base) (env : c.Environment) {t events}
    (p : SignPath fast os base c.authority c.cpu events t) (result : SignResult c.cpu t) :
    ∃ out, c.Execution env events out := by
  obtain ⟨m,steps,agree,platform,safe⟩ :=
    p.interleave c.text c.grants env 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at steps
  exact ⟨_,⟨t,p,result⟩,steps,c.invocation.publish_result result platform agree,p.bounded,safe⟩

theorem Call.paired (c d : Call fast os base) (left : c.Environment) (right : d.Environment)
    (same : PublicCall c.cpu d.cpu) :
    ∃ u v ev, c.Execution left ev u ∧ d.Execution right ev v := by
  obtain ⟨u,v,ev,p,q,h,g⟩ := c.invocation.paired d.invocation same
  obtain ⟨a,one⟩ := c.realize left p h
  obtain ⟨b,two⟩ := d.realize right q g
  exact ⟨a,b,ev,one,two⟩

noncomputable def specification (fast : Bool) (os : SignImage.X86_64.System) : BorrowedNative where
  State := Cpu
  Event := Crypto.X86_64.Event
  Call := Call fast os
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => borrowScope fast os base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env tick state := env.event tick state
  permittedEnvironment env tick state := env.permitted tick state
  result := Call.Returns
  stepBound := fun {base} _ => instructionBudget fast os base
  scheduled := Call.Execution
  costed := fun c env _ events out cost => c.Execution env events out ∧ cost = events.length
  samePublic := fun c d => PublicCall c.cpu d.cpu

namespace secp256k1_sign

noncomputable def requirements (fast : Bool) (os : SignImage.X86_64.System) : Stateless.Requirements := (specification fast os).requirements

theorem equal (fast : Bool) (os : SignImage.X86_64.System) : Stateless.Equal (requirements fast os) := by
  refine (specification fast os).equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    change Call fast os base at c
    obtain ⟨t,events,path,result⟩ := c.invocation.run
    obtain ⟨out,proof⟩ := c.realize env path result
    refine ⟨out,events,proof,proof.2.2.2.1,proof.2.2.1,?_⟩
    intro event seen access hit
    exact (List.mem_singleton.mp hit).symm ▸ proof.2.2.2.2 event seen
  · intro base c d left right same _
    change Call fast os base at c d
    obtain ⟨u,v,ev,h,g⟩ := c.paired d left right same
    exact ⟨u,v,ev,ev.length,⟨h,rfl⟩,g,rfl⟩
  · intro base c env profile events out cost run
    exact run.1

end secp256k1_sign
end Crypto.Secp256k1.Sign.X86_64
