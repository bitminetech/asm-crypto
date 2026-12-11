import Proofs.Ed25519PointMul.X86EntryReplay
import Proofs.Ed25519PointAdd.X86NativePath
import Proofs.Ed25519PointDouble.X86NativePath

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Environment Event MemoryEffect ObservedByte ReadsAgree ReportedAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority authorized_event)

abbrev addBase (base : Val) := base + BitVec.ofNat 64 addOffset
abbrev doubleBase (base : Val) := base + BitVec.ofNat 64 doubleOffset

def textFootprint (base p : Val) : Prop :=
  (∃ j < byteLength pointMulImage, p = base + BitVec.ofNat 64 j) ∨
    (∃ j < byteLength PointAdd.X86_64.instructions, p = addBase base + BitVec.ofNat 64 j) ∨
    (∃ j < byteLength PointDouble.X86_64.instructions, p = doubleBase base + BitVec.ofNat 64 j) ∨
    (∃ op j, j < byteLength (PointAdd.X86_64.childBytes op) ∧
      p = PointAdd.X86_64.childBase (addBase base) op + BitVec.ofNat 64 j) ∨
    (∃ op j, j < byteLength (PointDouble.X86_64.childBytes op) ∧
      p = PointDouble.X86_64.childBase (doubleBase base) op + BitVec.ofNat 64 j)

def returnImage := pointMulImage.drop 118

theorem returnImage_inside (base : Val) {j : Nat} (h : j < byteLength returnImage) :
    ∃ k < byteLength pointMulImage, base + 612#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 k := by
  have shortened : byteLength returnImage = 18 := by decide +kernel
  have complete : byteLength pointMulImage = 630 := by decide +kernel
  refine ⟨612+j, by omega, ?_⟩
  rw [BitVec.ofNat_add]
  exact BitVec.add_assoc _ _ _

inductive NativeFetch (base : Val) (s : Cpu) (i : Instr) : Prop where
  | returning (found : Crypto.Poly1305.X86_64.fetch returnImage (base + 612#64) s = some i)
  | wrapper (found : Crypto.X86_64.FieldReplay.fetch pointDecode pointMulImage base s = some i)
  | add (found : PointAdd.X86_64.NativeFetch (addBase base) s i)
  | double (found : PointDouble.X86_64.NativeFetch (doubleBase base) s i)

private theorem NativeFetch.overlay {base : Val} {scope : BorrowScope} {s : Cpu} {i : Instr} {m : Mem}
    (found : NativeFetch base s i) (same : KeepsBorrowed scope s.mem.read m.read)
    (textHeld : ∀ p, textFootprint base p → scope.protected p) :
    NativeFetch base {s with mem := m} i := by
  have wrapper (j : Nat) (h : j < byteLength pointMulImage) := textHeld _ (.inl ⟨j, h, rfl⟩)
  have add (j : Nat) (h : j < byteLength PointAdd.X86_64.instructions) :=
    textHeld _ (.inr (.inl ⟨j, h, rfl⟩))
  have double (j : Nat) (h : j < byteLength PointDouble.X86_64.instructions) :=
    textHeld _ (.inr (.inr (.inl ⟨j, h, rfl⟩)))
  have addField (op : PointAdd.Operation) (j : Nat) (h : j < byteLength (PointAdd.X86_64.childBytes op)) :=
    textHeld _ (.inr (.inr (.inr (.inl ⟨op, j, h, rfl⟩))))
  have doubleField (op : PointDouble.Operation) (j : Nat) (h : j < byteLength (PointDouble.X86_64.childBytes op)) :=
    textHeld _ (.inr (.inr (.inr (.inr ⟨op, j, h, rfl⟩))))
  cases found with
  | returning h => exact .returning ((Crypto.Poly1305.X86_64.fetch_agrees same
      (fun _ within => textHeld _ (.inl (returnImage_inside base within)))).trans h)
  | wrapper h => exact .wrapper ((Crypto.X86_64.FieldReplay.fetch_agrees same wrapper).trans h)
  | add h =>
    cases h with
    | returning h => exact .add (.returning ((Crypto.Poly1305.X86_64.fetch_agrees same add).trans h))
    | wrapper h => exact .add (.wrapper ((Crypto.X86_64.FieldReplay.fetch_agrees same add).trans h))
    | child op h => exact .add (.child op ((Crypto.Poly1305.X86_64.fetch_agrees same (addField op)).trans h))
    | add h => exact .add (.add ((Crypto.Ed25519.Add.X86_64.fetch_agrees same (addField .add)).trans h))
    | sub h => exact .add (.sub ((Crypto.X25519.Add.X86_64.fetch_agrees same (addField .sub)).trans h))
  | double h =>
    cases h with
    | returning h => exact .double (.returning ((Crypto.Poly1305.X86_64.fetch_agrees same double).trans h))
    | wrapper h => exact .double (.wrapper ((Crypto.X86_64.FieldReplay.fetch_agrees same double).trans h))
    | child op h => exact .double (.child op ((Crypto.Poly1305.X86_64.fetch_agrees same (doubleField op)).trans h))
    | add h => exact .double (.add ((Crypto.Ed25519.Add.X86_64.fetch_agrees same (doubleField .add)).trans h))
    | sub h => exact .double (.sub ((Crypto.X25519.Add.X86_64.fetch_agrees same (doubleField .sub)).trans h))

inductive NativeForm (s : Cpu) (i : Instr) (data : List DataAccess) : Prop where
  | standard (form : Crypto.Ed25519.FePow.X86_64.LinkedForm i)
      (observed : Crypto.Poly1305.X86_64.localAccesses s i = some data)
  | seed (form : Crypto.BlsFpNeg.X86_64.LocalForm i)
      (observed : Crypto.BlsFpNeg.X86_64.localAccesses s i = some data)
  | control (empty : data = []) (unchanged : ∀ m, step i {s with mem := m} = {step i s with mem := m})
      (keepsMemory : (step i s).mem = s.mem)
      (keepsPlatform : Crypto.X86_64.platformState (step i s) = Crypto.X86_64.platformState s) :
      NativeForm s i data

theorem NativeForm.overlay {s : Cpu} {i : Instr} {data : List DataAccess} {m : Mem}
    (h : NativeForm s i data) : NativeForm {s with mem := m} i data := by
  cases h with
  | standard form seen => exact .standard form ((Crypto.Poly1305.X86_64.localAccesses_overlay ..).trans seen)
  | seed form seen => exact .seed form ((Crypto.BlsFpNeg.X86_64.localAccesses_overlay ..).trans seen)
  | control empty overlay keeps frame =>
    refine .control empty (fun n => ?_) ?_ ?_
    · rw [overlay n, overlay m]
    · rw [overlay m]
    · rw [overlay m]
      exact frame

theorem NativeForm.memory {s : Cpu} {i : Instr} {data : List DataAccess} (h : NativeForm s i data)
    (m : Mem) (live : s.ms = none) (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases h with
  | standard form seen => exact form.memory_effect s m data live seen reads
  | seed form seen => exact Crypto.BlsFpNeg.X86_64.local_memory_effect i s m data form live seen reads
  | control _ overlay keeps _ => exact ⟨.none, fun _ h => False.elim h, keeps, overlay m⟩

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

theorem NativePath.keepsNonWritable {base : Val} {auth : Authority} {s out : Cpu} {events : List Event}
    (path : NativePath base auth s events out) (p : Val) (denied : ¬auth.writable p) :
    out.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step before out i data rest live fetch form rights tail ih =>
    obtain ⟨patch, touches, after, _⟩ := form.memory before.mem live (fun _ _ => rfl)
    have untouched : ¬patch.touches p := by
      intro h
      obtain ⟨a, present, writes, location⟩ := touches p h
      exact denied (by simpa [writes] using (rights.2 a present p location).2)
    exact ih.trans (after ▸ patch.frame before.mem p untouched)

theorem NativePath.keepsLoaded {base : Val} {auth : Authority} {s out : Cpu} {events : List Event}
    (path : NativePath base auth s events out) {bytes : List (Array UInt8)} {addr : Val}
    (code : Crypto.Poly1305.X86_64.CodeAuthority bytes addr auth)
    (loaded : Crypto.X86_64.FieldReplay.loaded bytes addr s) :
    Crypto.X86_64.FieldReplay.loaded bytes addr out := by
  intro j fit
  change UInt8.ofBitVec (out.mem.read (addr + BitVec.ofNat 64 j)) = _
  rw [path.keepsNonWritable _ (code.separate _ (code.code j fit).2)]
  exact loaded j fit

theorem NativePath.platform {base : Val} {auth : Authority} {s out : Cpu} {events : List Event}
    (path : NativePath base auth s events out) :
    Crypto.X86_64.platformState out = Crypto.X86_64.platformState s := by
  induction path with
  | nil => rfl
  | step live _ form _ _ ih =>
    exact ih.trans (by
      cases form with
      | standard f _ => exact f.platform _ live
      | seed f _ => exact f.platform _ live
      | control _ _ _ frame => exact frame
)

inductive ScheduledPath (base : Val) {scope : BorrowScope} (auth : Authority) (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : ScheduledPath base auth env tick s [] s
  | step {tick : Nat} {s out : Cpu} {i : Instr} {data : List DataAccess} {rest : List Event}
      (live : s.ms = none) (fetched : NativeFetch base {s with mem := env.memory tick s} i)
      (form : NativeForm s i data) (rights : PermittedAccesses auth s i data)
      (tail : ScheduledPath base auth env (tick + 1) (X86.step i {s with mem := env.memory tick s}) rest out) :
      ScheduledPath base auth env tick s ((s.rip, i, data) :: rest) out

theorem NativePath.widen {base : Val} {small ambient : Authority}
    {s out : Cpu} {events : List Event}
    (path : NativePath base small s events out)
    (readable : ∀ p, small.readable p → ambient.readable p)
    (writable : ∀ p, small.writable p → ambient.writable p)
    (executable : ∀ p, small.executable p → ambient.executable p) :
    NativePath base ambient s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form rights _ ih =>
    refine .step live fetched form ⟨fun p h => ⟨(rights.1 p h).1, executable p (rights.1 p h).2⟩, ?_⟩ ih
    intro a present p hit
    obtain ⟨address, grant⟩ := rights.2 a present p hit
    refine ⟨address, ?_⟩
    by_cases writing : a.write = true
    · simpa only [if_pos writing] using writable p (by simpa only [if_pos writing] using grant)
    · simpa only [if_neg writing] using readable p (by simpa only [if_neg writing] using grant)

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

theorem NativePath.scheduled {base : Val} {auth : Authority} {scope : BorrowScope}
    (textHeld : ∀ p, textFootprint base p → scope.protected p) {s out : Cpu} {events : List Event}
    (path : NativePath base auth s events out)
    (scopeRights : Crypto.HMACSHA256.X86_64.ScopedAuthority scope auth)
    (env : Environment scope)
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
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
    refine ⟨result, .step live (fetched.overlay before textHeld) form.overlay rights ?_, kept⟩
    change ScheduledPath base auth env (tick + 1) (X86.step i {s with mem := incoming}) rest {out with mem := result}
    rwa [stepState]

open Crypto.Poly1305.X86_64 (Replay)
open Crypto.SHA512Block.X86_64
  (MachineSeedAccess MachineSeedReplay MachineSeedCallView seedDecode seedCall seedCallAccess blockObservation seedReplay_observed)

theorem NativePath.ofReturn {base : Val} {auth : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (path : Replay returnImage (base + 612#64) auth s ops events out) : NativePath base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    exact .step live (.returning fetched) (.standard (.ordinary (.localInstruction form)) seen) grants ih

theorem NativePath.ofSeed {base : Val} {auth : Authority} {s out : Cpu} {ops : List Instr} {events : List Event}
    (path : MachineSeedReplay pointDecode pointMulImage base auth s ops events out) :
    NativePath base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih => exact .step live (.wrapper fetched) (.seed form observed) grants ih

private theorem seedLength {base : Val} {auth : Authority} {s out : Cpu}
    {ops : List Instr} {events : List Event}
    (path : MachineSeedReplay pointDecode pointMulImage base auth s ops events out) :
    events.length = ops.length := by
  induction path with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem NativePath.ofSeedAccess {base : Val} {auth : Authority} {s : Cpu} {ops : List Instr}
    (path : MachineSeedAccess pointDecode pointMulImage base auth s ops) :
    ∃ events, NativePath base auth s events (run ops s) ∧ events.length = ops.length ∧ events = blockObservation ops s := by
  have ran := seedReplay_observed path
  exact ⟨_, .ofSeed ran, seedLength ran, rfl⟩

theorem NativePath.ofDirect {base : Val} {auth : Authority} {s : Cpu} {disp : Val}
    (live : s.ms = none)
    (view : MachineSeedCallView pointDecode pointMulImage base auth s (X86.step (seedCall disp) s) disp) :
    NativePath base auth s [(s.rip, seedCall disp, seedCallAccess s)] (X86.step (seedCall disp) s) :=
  .step live (.wrapper view.fetched) (.standard (.ordinary (.directCall disp rfl)) rfl) view.grant (.nil _)

theorem NativePath.ofAdd {base : Val} {auth : Authority} {s out : Cpu} {events : List Event}
    (path : PointAdd.X86_64.NativePath (addBase base) auth s events out) :
    NativePath base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form rights _ ih =>
    cases form with
    | standard op seen => exact .step live (.add fetched) (.standard op seen) rights ih
    | seed op seen => exact .step live (.add fetched) (.seed op seen) rights ih

theorem NativePath.ofDouble {base : Val} {auth : Authority} {s out : Cpu} {events : List Event}
    (path : PointDouble.X86_64.NativePath (doubleBase base) auth s events out) :
    NativePath base auth s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetched form rights _ ih =>
    cases form with
    | standard op seen => exact .step live (.double fetched) (.standard op seen) rights ih
    | seed op seen => exact .step live (.double fetched) (.seed op seen) rights ih

end Crypto.Ed25519.PointMul.X86_64
