import Proofs.HKDFSHA256.X86ExpandProfileFinish

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256.X86_64
open Crypto.HMACSHA256.KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

inductive ExpandProfilePath (fast : Bool) (os : System) (base : Val) (au : Authority)
    (s : Cpu) (b : ExpandBuffers) : Cpu → List Event → Cpu → Prop where
  | localSteps {a z : Cpu} {events}
      (steps : LinkedExecution base (expandProfileAuthority fast os base b s au) a events z) :
      ExpandProfilePath fast os base au s b a events z
  | keyCall {called out : Cpu} {prk : ByteList} {events}
      (steps : EntryKeyPath fast os (routineAddress base key) called prk b.prk.bytes au events out)
      (scope : NestedScope (profileKeyScope fast os (routineAddress base key) called b.prk.bytes)
        (expandProfileScope fast os base b s))
      (stable : ∀ p, ¬ (expandProfileScope fast os base b s).exclusive p → out.mem.read p = called.mem.read p) :
      ExpandProfilePath fast os base au s b called events out
  | finishCall {called out after : Cpu} {inner : ByteList} {k0 : HmacKeyBlock}
      (body : ProfileFinishBody fast os (routineAddress base finish) (enteredFrame .finish called) after inner k0
        (b.scratch.bytes - 8) au)
      (steps : ProfileFinishLocalSteps fast os (routineAddress base finish) called after out inner k0
        (b.scratch.bytes - 8) au body)
      (caller : ProfileFinishCaller fast os (routineAddress base finish) called inner k0 (b.scratch.bytes - 8) au)
      (scope : NestedScope (profileFinishScope fast os (routineAddress base finish) called (b.scratch.bytes - 8))
        (expandProfileScope fast os base b s))
      (stable : ∀ p, ¬ (expandProfileScope fast os base b s).exclusive p → out.mem.read p = called.mem.read p) :
      ExpandProfilePath fast os base au s b called
        (finishProfileFront fast os (routineAddress base finish) called ++ body.innerEvents ++
          finishProfileMiddle fast os (routineAddress base finish) called ++ body.outerEvents ++
          finishProfileTail (routineAddress base finish) called) out
  | append {a m z : Cpu} {before after}
      (front : ExpandProfilePath fast os base au s b a before m)
      (back : ExpandProfilePath fast os base au s b m after z) :
      ExpandProfilePath fast os base au s b a (before ++ after) z

theorem ExpandProfilePath.frame {fast os base au s b a events z}
    (path : ExpandProfilePath fast os base au s b a events z) :
    ∀ p, ¬ (expandProfileScope fast os base b s).exclusive p → z.mem.read p = a.mem.read p := by
  induction path with
  | localSteps steps => exact fun p off => steps.keeps_readonly p (fun h => off h.2)
  | keyCall _ _ stable => exact stable
  | finishCall _ _ _ _ stable => exact stable
  | append _ _ a z => exact fun p off => (z p off).trans (a p off)

theorem ExpandProfilePath.code {fast os base au s b prk info length events z}
    (path : ExpandProfilePath fast os base au s b s events z)
    (g : ProfileExpandCaller fast os base au s b prk info length) :
    ∀ p, expandProfileCode fast os base p → z.mem.read p = s.mem.read p := by
  intro p code
  exact path.frame p (fun h => g.valid.codeReadOnly p code
    (h.elim Or.inl (fun h => h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ And.left))))

theorem ExpandProfilePath.image {fast os base au s b prk info length events z}
    (path : ExpandProfilePath fast os base au s b s events z)
    (g : ProfileExpandCaller fast os base au s b prk info length) :
    expand.Loaded (routineAddress base expand) z.mem.read :=
  fun j hj => (path.code g _ (.inl (Crypto.ARM64.Imported.caller_region_contains_offset
    (expandImage base) g.expandValid j hj))).trans (g.loaded j hj)

abbrev ExpandEnvironment (fast : Bool) (os : System) (base : Val) (b : ExpandBuffers) (s : Cpu) :=
  Environment (expandProfileScope fast os base b s)

inductive ExpandProfileScheduled (fast : Bool) (os : System) (base : Val) (au : Authority)
    (s : Cpu) (b : ExpandBuffers) (env : ExpandEnvironment fast os base b s) :
    Nat → Cpu → List Event → Cpu → Prop where
  | localSteps {tick a events z}
      (steps : LinkedSchedule base (expandProfileAuthority fast os base b s au) env tick a events z) :
      ExpandProfileScheduled fast os base au s b env tick a events z
  | keyCall {tick called a events z}
      (steps : EntryKeyScheduled fast os (routineAddress base key) called b.prk.bytes au env tick a events z) :
      ExpandProfileScheduled fast os base au s b env tick a events z
  | finishCall {tick called a events z}
      (steps : EntryFinishScheduled fast os (routineAddress base finish) called (b.scratch.bytes - 8) au env tick a events z) :
      ExpandProfileScheduled fast os base au s b env tick a events z
  | append {tick a m z front back}
      (before : ExpandProfileScheduled fast os base au s b env tick a front m)
      (after : ExpandProfileScheduled fast os base au s b env (tick + front.length) m back z) :
      ExpandProfileScheduled fast os base au s b env tick a (front ++ back) z

theorem ExpandProfilePath.schedule {fast os base au s b a events z}
    (path : ExpandProfilePath fast os base au s b a events z) (env : ExpandEnvironment fast os base b s)
    (tick : Nat) (initial : Mem) (kept : KeepsBorrowed (expandProfileScope fast os base b s) a.mem.read initial.read) :
    ∃ out, ExpandProfileScheduled fast os base au s b env tick {a with mem := initial} events {z with mem := out} ∧
      KeepsBorrowed (expandProfileScope fast os base b s) z.mem.read out.read ∧
      (∀ e ∈ events, CallAccess (expandProfileScope fast os base b s) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      FinishSHAPlatform z = FinishSHAPlatform a := by
  induction path generalizing tick initial with
  | localSteps run =>
    have localScope : ScopedAuthority (expandProfileScope fast os base b s) (expandProfileAuthority fast os base b s au) :=
      ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩
    have owned := run.borrowed_accesses localScope
    obtain ⟨out, actual, cells⟩ := run.schedule env owned tick initial kept
    exact ⟨out, .localSteps actual, cells, owned, platformSame run.platform⟩
  | keyCall run scope _ =>
    obtain ⟨out, actual, cells, owned, platform⟩ := run.schedule scope env tick initial kept
    exact ⟨out, .keyCall actual, cells, owned, platform⟩
  | finishCall body run caller scope _ =>
    obtain ⟨out, trace, actual, cells, owned, rfl, platform⟩ := run.entry_schedule caller scope env tick initial kept
    exact ⟨out, .finishCall actual, cells, owned, platform⟩
  | append _ _ ihA ihB =>
    obtain ⟨mid, front, keepMid, ownsFront, pA⟩ := ihA tick initial kept
    obtain ⟨out, back, keepOut, ownsBack, pB⟩ := ihB _ mid keepMid
    exact ⟨out, .append front back, keepOut,
      fun e h => (List.mem_append.mp h).elim (ownsFront e) (ownsBack e), pB.trans pA⟩

end Crypto.HKDFSHA256.X86_64
