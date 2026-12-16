import Proofs.KzgQuotientInDomain.X86Calls
import Proofs.KzgQuotientInDomain.X86Fragments
import Proofs.KzgBatchInverse.X86Schedule
import Proofs.KzgFrAdd.X86Path
import Proofs.KzgFrSub.X86Path

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState ReportedAccess Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.X86_64 (local_memory_effect)
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def batch (adx : Bool) (base : Val) := receiver adx base .batch

theorem mul_base (adx : Bool) (base : Val) :
    BatchInverse.X86_64.receiver adx (batch adx base) .forward = receiver adx base .mul := by
  unfold batch receiver BatchInverse.X86_64.receiver
  rw [BitVec.add_assoc]
  cases adx <;> rfl

private theorem add_outside {bytes : List (Array UInt8)} {base : Val} {a : Authority}
    {s t : Cpu} {ops : List Instr} {es : List Event}
    (run : Crypto.P256.ModAdd.X86_64.Replay bytes base a s ops es t)
    (p : Val) (readonly : ¬a.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t i tail events data live _ form seen grants _ ih =>
    obtain ⟨effect,touch,memory,_⟩ := local_memory_effect s s.mem i data form live seen (fun _ _ => rfl)
    have unstored : ¬effect.touches p := by
      intro hit
      obtain ⟨u,present,writes,witness⟩ := touch p hit
      exact readonly (by simpa [writes] using (grants.2 u present p witness).2)
    exact ih.trans (by rw [memory]; exact effect.frame _ _ unstored)

private theorem sub_outside {bytes : List (Array UInt8)} {base : Val} {a : Authority}
    {s t : Cpu} {ops : List Instr} {es : List Event}
    (run : Crypto.Kzg.FrSub.X86_64.Replay bytes base a s ops es t)
    (p : Val) (readonly : ¬a.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t i tail events data live _ form seen grants _ ih =>
    obtain ⟨effect,touch,memory,_⟩ := local_memory_effect s s.mem i data form live seen (fun _ _ => rfl)
    have unstored : ¬effect.touches p := by
      intro hit
      obtain ⟨u,present,writes,witness⟩ := touch p hit
      exact readonly (by simpa [writes] using (grants.2 u present p witness).2)
    exact ih.trans (by rw [memory]; exact effect.frame _ _ unstored)

inductive Walk (adx : Bool) (base : Val) (a : Authority) :
    Cpu → List Event → Cpu → Prop where
  | main {s t es} (path : LinkedReplay (mainFamily adx base) a s es t) :
      Walk adx base a s es t
  | child {s t es} (path : BatchInverse.X86_64.Walk adx (batch adx base) a s es t) :
      Walk adx base a s es t
  | add {s t ops es} (path : Crypto.P256.ModAdd.X86_64.Replay FrAdd.x86Instructions
      (receiver adx base .add) a s ops es t) : Walk adx base a s es t
  | sub {s t ops es} (path : Crypto.Kzg.FrSub.X86_64.Replay FrSub.x86Instructions
      (receiver adx base .sub) a s ops es t) : Walk adx base a s es t
  | append {s t u es fs} (first : Walk adx base a s es t)
      (last : Walk adx base a t fs u) : Walk adx base a s (es ++ fs) u

inductive Schedule (adx : Bool) (base : Val) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | main {k s t es} (path : LinkedSchedule (mainFamily adx base) a env k s es t) :
      Schedule adx base a env k s es t
  | child {k s t es} (path : BatchInverse.X86_64.Schedule adx (batch adx base) a env k s es t) :
      Schedule adx base a env k s es t
  | add {k s t es} (path : Crypto.P256.ModAdd.X86_64.ScheduledExecution FrAdd.x86Instructions
      (receiver adx base .add) a env k s es t) : Schedule adx base a env k s es t
  | sub {k s t es} (path : Crypto.Kzg.FrSub.X86_64.ScheduledExecution FrSub.x86Instructions
      (receiver adx base .sub) a env k s es t) : Schedule adx base a env k s es t
  | append {k s t u es fs} (first : Schedule adx base a env k s es t)
      (last : Schedule adx base a env (k + es.length) t fs u) : Schedule adx base a env k s (es ++ fs) u

variable {adx : Bool} {base : Val} {a : Authority} {s t : Cpu} {es : List Event} {scope : BorrowScope}

private theorem platform {s t : Cpu} (e : platformState t = platformState s) :
    abiPlatform t = abiPlatform s :=
  congrArg (fun x => (x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2)) e

theorem Walk.keeps_platform (p : Walk adx base a s es t) : abiPlatform t = abiPlatform s := by
  induction p with
  | main p => exact platform p.keeps_platform
  | child p => exact p.keeps_platform
  | add p => exact platform (Crypto.Kzg.FrAdd.X86_64.Replay.keeps_platform p)
  | sub p => exact platform (Crypto.Kzg.FrSub.X86_64.Replay.keeps_platform p)
  | append _ _ x y => exact y.trans x

theorem Walk.keeps_unwritable (p : Walk adx base a s es t) (ptr : Val) (no : ¬a.writable ptr) :
    t.mem.read ptr = s.mem.read ptr := by
  induction p with
  | main p | child p => exact p.keeps_unwritable ptr no
  | add p => exact add_outside p ptr no
  | sub p => exact sub_outside p ptr no
  | append _ _ x y => exact y.trans x

structure CodeHeld (adx : Bool) (base : Val) (scope : BorrowScope) : Prop where
  main : ∀ j < byteLength (instructions adx), scope.protected (base + BitVec.ofNat 64 j)
  child : BatchInverse.X86_64.CodeHeld adx (batch adx base) scope
  add : ∀ j < byteLength FrAdd.x86Instructions, scope.protected (receiver adx base .add + BitVec.ofNat 64 j)
  sub : ∀ j < byteLength FrSub.x86Instructions, scope.protected (receiver adx base .sub + BitVec.ofNat 64 j)

theorem Walk.borrowed_accesses (p : Walk adx base a s es t) (rights : ScopedAuthority scope a) :
    ∀ e ∈ es, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction p with
  | main p | child p | add p | sub p => exact p.borrowed_accesses rights
  | append _ _ x y =>
    intro e present
    exact (List.mem_append.mp present).elim (x e) (y e)

theorem Walk.scheduled (p : Walk adx base a s es t) (env : Environment scope)
    (rights : ScopedAuthority scope a) (held : CodeHeld adx base scope)
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, Schedule adx base a env tick {s with mem := m} es {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction p generalizing tick m with
  | main p =>
    obtain ⟨o,path,h⟩ := p.scheduled env rights (fun _ => held.main) tick m same
    exact ⟨o,.main path,h⟩
  | child p =>
    obtain ⟨o,path,h⟩ := p.scheduled env rights held.child tick m same
    exact ⟨o,.child path,h⟩
  | add p =>
    obtain ⟨o,path,h⟩ := p.scheduled env rights held.add tick m same
    exact ⟨o,.add path,h⟩
  | sub p =>
    obtain ⟨o,path,h⟩ := p.scheduled env rights held.sub tick m same
    exact ⟨o,.sub path,h⟩
  | @append s t u first last _ _ x y =>
    obtain ⟨n,p,h⟩ := x tick m same
    obtain ⟨o,q,l⟩ := y (tick + first.length) n h
    exact ⟨o,.append p q,l⟩

end Crypto.Kzg.QuotientInDomain.X86_64
