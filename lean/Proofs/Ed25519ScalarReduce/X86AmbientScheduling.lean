import Proofs.Ed25519ScalarReduce.X86Equal
import Proofs.Ed25519ScalarMul.X86Ambient

namespace Crypto.X86_64.Linked
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (fetch_agrees)
variable {Image : Type}

theorem LinkedReplay.scheduled_owned {family : Family Image} {authority : Authority} {s t : Cpu}
    {events : List Event} (run : LinkedReplay family authority s events t)
    {scope : BorrowScope} (env : Environment scope) (rights : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2))
    (image : ∀ r : Image, ∀ j < byteLength (family.bytes r),
      scope.protected (family.address r + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, LinkedSchedule family authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t r i events data live fetched form observed grants _ ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have owned : CallAccess scope (ReportedAccess s.rip i data) :=
      rights _ (List.mem_cons_self ..)
    have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
    obtain ⟨effect, _, memory, stepState⟩ := family.memory_effect form s incoming data live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    have tailRights : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
      intro e hit; exact rights e (List.mem_cons_of_mem _ hit)
    obtain ⟨out, executed, preserved⟩ := ih tailRights (tick + 1) (effect.apply incoming) after
    have atSite := (fetch_agrees (decoder := family.decoder r) before (image r)).trans fetched
    have observed' : family.observes r current i = some data := by rw [family.observes_overlay, observed]
    refine ⟨out, .step live atSite form observed' grants ?_, preserved⟩
    change LinkedSchedule family authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed


end Crypto.X86_64.Linked
