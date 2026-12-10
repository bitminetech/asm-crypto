import Proofs.BlsG1Mul.X86StandardInspectPublic
import Proofs.BlsFp6Mul.X86Authority

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess ReadsAgree)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (fetch_agrees)

def clippedAuthority (outer : Authority) (scope : BorrowScope) (code : Val → Prop) : Authority :=
  ⟨fun p => outer.readable p ∧ scope.protected p,
   fun p => outer.writable p ∧ scope.exclusive p,
   fun p => outer.executable p ∧ code p⟩

theorem clipped_scoped (outer : Authority) (scope : BorrowScope) (code : Val → Prop)
    (held : ∀ p, code p → scope.protected p) :
    ScopedAuthority scope (clippedAuthority outer scope code) :=
  ⟨fun _ h => h.2,fun _ h => h.2,fun p h => held p h.2⟩

theorem clipped_subset (outer : Authority) (scope : BorrowScope) (code : Val → Prop) :
    Crypto.BlsFp6Mul.X86_64.Subset (clippedAuthority outer scope code) outer :=
  ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩

theorem clipped_code_authority (outer : Authority) (scope : BorrowScope) (code : Val → Prop)
    (bytes : List (Array UInt8)) (base : Val)
    (executable : ∀ j < byteLength bytes, canonical (base + BitVec.ofNat 64 j) = true ∧
      outer.executable (base + BitVec.ofNat 64 j))
    (inside : ∀ j < byteLength bytes, code (base + BitVec.ofNat 64 j))
    (apart : ∀ p, code p → ¬scope.exclusive p) :
    Crypto.Poly1305.X86_64.CodeAuthority bytes base (clippedAuthority outer scope code) :=
  ⟨fun j h => ⟨(executable j h).1,(executable j h).2,inside j h⟩,
    fun p h w => apart p h.2 w.2⟩


theorem clipped_readable (outer : Authority) (scope : BorrowScope) (code : Val → Prop)
    (region : Region) (read : ∀ p, region.Contains p → canonical p = true ∧ outer.readable p)
    (held : ∀ p, region.Contains p → scope.protected p) :
    ∀ p, region.Contains p → canonical p = true ∧ (clippedAuthority outer scope code).readable p := by
  intro p hit
  exact ⟨(read p hit).1,(read p hit).2,held p hit⟩

theorem clipped_writable (outer : Authority) (scope : BorrowScope) (code : Val → Prop)
    (region : Region) (write : ∀ p, region.Contains p → canonical p = true ∧ outer.writable p)
    (held : ∀ p, region.Contains p → scope.exclusive p) :
    ∀ p, region.Contains p → canonical p = true ∧ (clippedAuthority outer scope code).writable p := by
  intro p hit
  exact ⟨(write p hit).1,(write p hit).2,held p hit⟩

theorem linked_weaken {Image : Type} {family : Family Image} {a b : Authority}
    (held : Crypto.BlsFp6Mul.X86_64.Subset a b) {s out : Cpu} {events : List Event}
    (path : LinkedReplay family a s events out) : LinkedReplay family b s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (Crypto.BlsFp6Mul.X86_64.permits_weaken held grants) ih

theorem scheduled_owned {Image : Type} {family : Family Image} {authority : Authority}
    {s t : Cpu} {events : List Event} (run : LinkedReplay family authority s events t)
    {scope : BorrowScope} (env : Environment scope)
    (rights : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2))
    (image : ∀ r : Image, ∀ j < byteLength (family.bytes r),
      scope.protected (family.address r + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, LinkedSchedule family authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m,.nil _ _,same⟩
  | @step s t r i events data live fetched form observed grants _ ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have owned : CallAccess scope (ReportedAccess s.rip i data) := rights _ (List.mem_cons_self ..)
    have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
    obtain ⟨effect,_,memory,stepState⟩ := family.memory_effect form s incoming data live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]; exact effect.keeps before
    have rest : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) :=
      fun e hit => rights e (List.mem_cons_of_mem _ hit)
    obtain ⟨out,executed,preserved⟩ := ih rest (tick+1) (effect.apply incoming) after
    have atSite := (fetch_agrees (decoder := family.decoder r) before (image r)).trans fetched
    have observed' : family.observes r current i = some data := by rw [family.observes_overlay,observed]
    refine ⟨out,.step live atSite form observed' grants ?_,preserved⟩
    change LinkedSchedule family authority env (tick+1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

#print axioms clipped_readable
#print axioms clipped_writable
#print axioms clipped_scoped
#print axioms clipped_code_authority
#print axioms linked_weaken
#print axioms scheduled_owned
end Crypto.BlsG1Mul.Standard.X86_64
