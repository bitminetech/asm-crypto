import Proofs.Ed25519PointDecode.X86ControlReplay
import Proofs.Ed25519PointAdd.X86NativePath
import Proofs.Ed25519PointEncode.X86NativeReplay

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Environment Event MemoryEffect ObservedByte ReadsAgree ReportedAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses authorized_event)

def mulBase (base : Val) : Val := base + BitVec.ofNat 64 mulOffset
def addBase (base : Val) : Val := base + BitVec.ofNat 64 addOffset
def subBase (base : Val) : Val := base + BitVec.ofNat 64 subOffset
def powBase (base : Val) : Val := base + BitVec.ofNat 64 powOffset
def freezeBase (base : Val) : Val := base + BitVec.ofNat 64 freezeOffset

inductive NativeFetch (base : Val) (s : Cpu) (i : Instr) : Prop where
  | dispatch (atSite : Crypto.X86_64.FieldReplay.fetch decode instructions base s = some i)
  | power (atSite : Crypto.X86_64.FieldReplay.fetch Crypto.Ed25519.FePow.X86_64.powerDecode
      Crypto.Ed25519.FePow.X86_64.instructions (powBase base) s = some i)
  | multiply (atSite : Crypto.Poly1305.X86_64.fetch Crypto.Ed25519.FeMul.X86_64.instructions
      (mulBase base) s = some i)
  | add (atSite : Crypto.Ed25519.Add.X86_64.fetch Crypto.Ed25519.Add.X86_64.instructions
      (addBase base) s = some i)
  | sub (atSite : Crypto.X25519.Add.X86_64.fetch Crypto.Ed25519.Sub.X86_64.instructions
      (subBase base) s = some i)
  | freeze (atSite : Crypto.Ed25519.Freeze.X86_64.fetch Crypto.Ed25519.Freeze.x86Instructions
      (freezeBase base) s = some i)

theorem NativeFetch.overlay {base : Val} {scope : BorrowScope} {s : Cpu} {i : Instr} {m : Mem}
    (fetched : NativeFetch base s i) (same : KeepsBorrowed scope s.mem.read m.read)
    (decoder : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j))
    (power : ∀ j < byteLength Crypto.Ed25519.FePow.X86_64.instructions,
      scope.protected (powBase base + BitVec.ofNat 64 j))
    (multiply : ∀ j < byteLength Crypto.Ed25519.FeMul.X86_64.instructions,
      scope.protected (mulBase base + BitVec.ofNat 64 j))
    (add : ∀ j < byteLength Crypto.Ed25519.Add.X86_64.instructions,
      scope.protected (addBase base + BitVec.ofNat 64 j))
    (sub : ∀ j < byteLength Crypto.Ed25519.Sub.X86_64.instructions,
      scope.protected (subBase base + BitVec.ofNat 64 j))
    (freeze : ∀ j < byteLength Crypto.Ed25519.Freeze.x86Instructions,
      scope.protected (freezeBase base + BitVec.ofNat 64 j)) :
    NativeFetch base {s with mem := m} i := by
  cases fetched with
  | dispatch h => exact .dispatch ((Crypto.X86_64.FieldReplay.fetch_agrees same decoder).trans h)
  | power h => exact .power ((Crypto.X86_64.FieldReplay.fetch_agrees same power).trans h)
  | multiply h => exact .multiply ((Crypto.Poly1305.X86_64.fetch_agrees same multiply).trans h)
  | add h => exact .add ((Crypto.Ed25519.Add.X86_64.fetch_agrees same add).trans h)
  | sub h => exact .sub ((Crypto.X25519.Add.X86_64.fetch_agrees same sub).trans h)
  | freeze h => exact .freeze ((Crypto.Ed25519.Freeze.X86_64.fetch_agrees same freeze).trans h)

inductive NativeForm (s : Cpu) (i : Instr) (data : List DataAccess) : Prop where
  | standard (form : Crypto.Ed25519.FePow.X86_64.LinkedForm i)
      (observed : Crypto.Poly1305.X86_64.localAccesses s i = some data)
  | seed (form : Crypto.BlsFpNeg.X86_64.LocalForm i)
      (observed : Crypto.BlsFpNeg.X86_64.localAccesses s i = some data)
  | freeze (form : Crypto.Ed25519.Freeze.X86_64.LocalForm i)
      (observed : Crypto.Ed25519.Freeze.X86_64.localAccesses s i = some data)
  | clearTop (instr : i = Crypto.Ed25519.Freeze.X86_64.btr63 .r11) (accesses : data = [])

theorem NativeForm.overlay {s : Cpu} {i : Instr} {data : List DataAccess} {m : Mem}
    (h : NativeForm s i data) : NativeForm {s with mem := m} i data := by
  cases h with
  | clearTop eq empty => exact .clearTop eq empty
  | standard form seen => exact .standard form ((Crypto.Poly1305.X86_64.localAccesses_overlay ..).trans seen)
  | seed form seen => exact .seed form ((Crypto.BlsFpNeg.X86_64.localAccesses_overlay ..).trans seen)
  | freeze form seen => exact .freeze form ((Crypto.Ed25519.Freeze.X86_64.localAccesses_overlay ..).trans seen)

theorem NativeForm.memory {s : Cpu} {i : Instr} {data : List DataAccess} (h : NativeForm s i data)
    (m : Mem) (live : s.ms = none) (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases h with
  | clearTop eq empty =>
    subst i
    refine ⟨.none, fun _ h => False.elim h, ?_, ?_⟩
    · rw [resetTop _ live]
      rfl
    · rw [resetTop s live, resetTop ({s with mem := m} : Cpu) live]
      rfl
  | standard form seen => exact form.memory_effect s m data live seen reads
  | seed form seen => exact Crypto.BlsFpNeg.X86_64.local_memory_effect i s m data form live seen reads
  | freeze form seen => exact Crypto.Ed25519.Freeze.X86_64.local_memory_effect i s m data form live seen reads

inductive NativePath (base : Val) (auth : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : NativePath base auth s [] s
  | step {s out : Cpu} {i : Instr} {data : List DataAccess} {rest : List Event}
      (live : s.ms = none) (fetched : NativeFetch base s i) (form : NativeForm s i data)
      (rights : PermittedAccesses auth s i data) (tail : NativePath base auth (X86.step i s) rest out) :
      NativePath base auth s ((s.rip, i, data) :: rest) out

theorem NativePath.append {base : Val} {auth : Authority} {s t out : Cpu} {a b : List Event}
    (front : NativePath base auth s a t) (back : NativePath base auth t b out) :
    NativePath base auth s (a ++ b) out := by
  induction front with
  | nil => exact back
  | step live fetch form rights _ ih => exact .step live fetch form rights (ih back)

theorem NativePath.accesses {base : Val} {auth : Authority} {s out : Cpu} {events : List Event}
    (path : NativePath base auth s events out) {scope : BorrowScope}
    (scopeRights : Crypto.HMACSHA256.X86_64.ScopedAuthority scope auth) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction path with
  | nil => simp
  | step live fetch form rights tail ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | later
    · exact authorized_event scopeRights (fun p bytes => (rights.1 p bytes).2)
        (fun a member p hit => (rights.2 a member p hit).2)
    · exact ih e later

theorem NativePath.keeps {base : Val} {auth : Authority} {s out : Cpu} {events : List Event}
    (path : NativePath base auth s events out) (p : Val)
    (apart : ∀ e ∈ events, ¬ ObservedByte e.2.2 true p) : out.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step before out i data rest live fetch form rights tail ih =>
    obtain ⟨patch, touches, after, _⟩ := form.memory before.mem live (fun _ _ => rfl)
    have front := patch.frame before.mem p (fun hit => apart _ List.mem_cons_self (touches p hit))
    exact (ih (fun e found => apart e (List.mem_cons_of_mem _ found))).trans (after ▸ front)

theorem NativePath.platform {base : Val} {auth : Authority} {s out : Cpu} {events : List Event}
    (path : NativePath base auth s events out) :
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState s := by
  induction path with
  | nil => rfl
  | step live _ form _ _ ih =>
    exact ih.trans (by
      cases form with
      | clearTop eq _ =>
        cases eq
        rw [resetTop _ live]
        rfl
      | standard f _ => exact f.platform _ live
      | seed f _ => exact f.platform _ live
      | freeze f _ => exact f.platform _ live)

inductive ScheduledPath (base : Val) {scope : BorrowScope} (auth : Authority) (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledPath base auth env tick s [] s
  | step {tick : Nat} {s out : Cpu} {i : Instr} {data : List DataAccess} {rest : List Event}
      (live : s.ms = none) (fetched : NativeFetch base {s with mem := env.memory tick s} i)
      (form : NativeForm s i data) (rights : PermittedAccesses auth s i data)
      (tail : ScheduledPath base auth env (tick + 1) (X86.step i {s with mem := env.memory tick s}) rest out) :
      ScheduledPath base auth env tick s ((s.rip, i, data) :: rest) out

theorem ScheduledPath.widen {base : Val} {scope : BorrowScope} {small ambient : Authority}
    {env : Environment scope} {tick : Nat} {s out : Cpu} {events : List Event}
    (path : ScheduledPath base small env tick s events out)
    (readable : ∀ p, small.readable p → ambient.readable p)
    (writable : ∀ p, small.writable p → ambient.writable p)
    (executable : ∀ p, small.executable p → ambient.executable p) :
    ScheduledPath base ambient env tick s events out := by
  induction path with
  | nil => exact .nil _ _
  | step live fetched form rights _ ih =>
    refine .step live fetched form ⟨fun p h => ⟨(rights.1 p h).1, executable p (rights.1 p h).2⟩, ?_⟩ ih
    intro a present p hit
    obtain ⟨address, grant⟩ := rights.2 a present p hit
    refine ⟨address, ?_⟩
    by_cases writing : a.write = true
    · simpa only [if_pos writing] using writable p (by simpa only [if_pos writing] using grant)
    · simpa only [if_neg writing] using readable p (by simpa only [if_neg writing] using grant)

theorem NativePath.scheduled {base : Val} {scope : BorrowScope} {auth : Authority}
    {s out : Cpu} {events : List Event} (path : NativePath base auth s events out)
    (scopeRights : Crypto.HMACSHA256.X86_64.ScopedAuthority scope auth)
    (decoder : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j))
    (power : ∀ j < byteLength Crypto.Ed25519.FePow.X86_64.instructions,
      scope.protected (powBase base + BitVec.ofNat 64 j))
    (multiply : ∀ j < byteLength Crypto.Ed25519.FeMul.X86_64.instructions,
      scope.protected (mulBase base + BitVec.ofNat 64 j))
    (add : ∀ j < byteLength Crypto.Ed25519.Add.X86_64.instructions,
      scope.protected (addBase base + BitVec.ofNat 64 j))
    (sub : ∀ j < byteLength Crypto.Ed25519.Sub.X86_64.instructions,
      scope.protected (subBase base + BitVec.ofNat 64 j))
    (freeze : ∀ j < byteLength Crypto.Ed25519.Freeze.x86Instructions,
      scope.protected (freezeBase base + BitVec.ofNat 64 j))
    (env : Environment scope) (tick : Nat) (m : Mem)
    (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ result, ScheduledPath base auth env tick {s with mem := m} events {out with mem := result} ∧
      KeepsBorrowed scope out.mem.read result.read := by
  induction path generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s out i data rest live fetched form rights tail ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read :=
      same.trans (env.keeps tick current)
    have owned : CallAccess scope (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) scopeRights (fun p h => (rights.1 p h).2)
        (fun a present p h => (rights.2 a present p h).2)
    obtain ⟨effect, _, memory, stepState⟩ := form.memory incoming live (fun p h => before p (owned.1 p (.inr h)))
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨result, ran, kept⟩ := ih (tick + 1) (effect.apply incoming) after
    refine ⟨result, .step live (fetched.overlay before decoder power multiply add sub freeze) form.overlay rights ?_, kept⟩
    change ScheduledPath base auth env (tick + 1) (X86.step i {s with mem := incoming}) rest {out with mem := result}
    rwa [stepState]

end Crypto.Ed25519.PointDecode.X86_64
