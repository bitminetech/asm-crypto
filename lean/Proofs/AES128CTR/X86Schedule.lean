import Proofs.AES128CTR.X86Linked

namespace Crypto.AES128CTR.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.Keccak256 (byteLength)

def codeBytes (base : Val) (p : Val) : Prop :=
  ∃ (r : CtrRoutine) (i : Nat), i < byteLength r.bytes ∧ p = r.address base + BitVec.ofNat 64 i

theorem CtrNativeRun.scheduled_borrowed {base : Val} {authority : Authority} {s out : Cpu} {events : List Event}
    (run : CtrNativeRun base authority s events out) {scope : BorrowScope} (env : Environment scope)
    (rights : ScopedAuthority scope authority) (code : ∀ p, codeBytes base p → scope.protected p) :
    ∃ mem, CtrScheduledRun base authority env 0 s events {out with mem := mem} ∧
      KeepsBorrowed scope out.mem.read mem.read ∧
      ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨mem, actual, kept⟩ := run.scheduled env rights (fun r i fit => code _ ⟨r, i, fit, rfl⟩) 0 s.mem
    (KeepsBorrowed.refl scope s.mem.read)
  have same : ({s with mem := s.mem} : Cpu) = s := by cases s; rfl
  rw [same] at actual
  exact ⟨mem, actual, kept, run.borrowed_accesses rights⟩

structure TimingProfile where
  cost : Instr → Cpu → List DataAccess → Nat
  publicCost : Event → Nat
  law : ∀ i s accesses, CtrLocalForm i → cost i s accesses = publicCost (s.rip, i, accesses)

def instructionUnits : TimingProfile := ⟨fun _ _ _ => 1, fun _ => 1, fun _ _ _ _ => rfl⟩

def TimingProfile.traceCost (profile : TimingProfile) (events : List Event) : Nat :=
  (events.map profile.publicCost).sum

inductive CtrCostedRun (base : Val) (authority : Authority) (profile : TimingProfile) {scope : BorrowScope}
    (env : Environment scope) : Nat → Cpu → List Event → Cpu → Nat → Prop where
  | nil (tick : Nat) (s : Cpu) : CtrCostedRun base authority profile env tick s [] s 0
  | step {tick : Nat} {s t : Cpu} {r : CtrRoutine} {i : Instr} {events : List Event}
      {data : List DataAccess} {cost : Nat}
      (live : s.ms = none) (fetched : r.fetch base {s with mem := env.memory tick s} = some i)
      (form : CtrLocalForm i) (seen : ctrAccesses s i = some data) (grants : PermittedAccesses authority s i data)
      (raceFree : ¬ DataRace (ReportedAccess s.rip i data) (env.event tick s))
      (rest : CtrCostedRun base authority profile env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events t cost) :
      CtrCostedRun base authority profile env tick s ((s.rip, i, data) :: events) t
        (profile.cost i {s with mem := env.memory tick s} data + cost)

theorem CtrScheduledRun.costed {base : Val} {authority : Authority} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {s out : Cpu} {events : List Event} (run : CtrScheduledRun base authority env tick s events out)
    (profile : TimingProfile) : CtrCostedRun base authority profile env tick s events out (profile.traceCost events) := by
  induction run with
  | nil => exact .nil _ _
  | @step tick s t r i events data live fetched form seen grants free path ih =>
    have cost := profile.law i {s with mem := env.memory tick s} data form
    change profile.cost i {s with mem := env.memory tick s} data = profile.publicCost (s.rip, i, data) at cost
    simp only [TimingProfile.traceCost, List.map_cons, List.sum_cons, ← cost]
    exact .step live fetched form seen grants free ih

theorem CtrCostedRun.erase {base : Val} {authority : Authority} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {s out : Cpu} {events : List Event} {profile cost}
    (run : CtrCostedRun base authority profile env tick s events out cost) :
    CtrScheduledRun base authority env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form seen grants free _ ih => exact .step live fetched form seen grants free ih

end Crypto.AES128CTR.X86_64
