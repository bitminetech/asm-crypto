import Proofs.Ed25519Sign.X86Schedule

namespace Crypto.Ed25519.Verify.X86_64.Native

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess ReadsAgree MemoryEffect ObservedByte)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (fetch fetch_agrees)

-- The SysV x86-64 ABI makes XMM0 and XMM1 caller-saved.
def platformState (s : Cpu) := (s.fsBase, s.gsBase, s.mxcsr, s.mmx, s.flags.df, s.xmm.hi,
  fun r : {r : XmmReg // r ≠ .x0 ∧ r ≠ .x1} => s.getXmm r.val)

private theorem platform_of_sign {s t : Cpu}
    (same : Crypto.X86_64.platformState t = Crypto.X86_64.platformState s) :
    platformState t = platformState s := by
  have h1 := congrArg Prod.fst same
  have h2 := congrArg (fun a => a.2.1) same
  have h3 := congrArg (fun a => a.2.2.1) same
  have h4 := congrArg (fun a => a.2.2.2.1) same
  have h5 := congrArg (fun a => a.2.2.2.2.1) same
  have h6 := congrArg (fun a => a.2.2.2.2.2) same
  unfold Crypto.X86_64.platformState at h1 h2 h3 h4 h5 h6
  simp only [Prod.mk.injEq, platformState]
  change t.xmm = s.xmm at h3
  refine ⟨h1, h2, h4, h5, h6, congrArg Xmms.hi h3, ?_⟩
  funext reg
  unfold Cpu.getXmm
  rw [h3]

inductive WriteEffect
  | scalar (effect : MemoryEffect)
  | vector (address : Val) (value : BitVec 128)

def WriteEffect.apply : WriteEffect → Mem → Mem
  | .scalar effect, m => effect.apply m
  | .vector p v, m => (m.writeSize .q p (v.setWidth 64)).writeSize .q (p + 8) ((v >>> 64).setWidth 64)

def WriteEffect.touches : WriteEffect → Val → Prop
  | .scalar effect, p => effect.touches p
  | .vector base _, p => ∃ j < 16, p = base + BitVec.ofNat 64 j

private theorem WriteEffect.frame (effect : WriteEffect) (m : Mem) (p : Val)
    (outside : ¬effect.touches p) : (effect.apply m).read p = m.read p := by
  cases effect with
  | scalar effect => exact effect.frame m p outside
  | vector base v =>
    let first : MemoryEffect := .write .q base (v.setWidth 64)
    let last : MemoryEffect := .write .q (base + 8) ((v >>> 64).setWidth 64)
    change (last.apply (first.apply m)).read p = m.read p
    rw [last.frame, first.frame]
    · rintro ⟨j, fit, whereP⟩
      exact outside ⟨j, by change j < 8 at fit; omega, whereP⟩
    · rintro ⟨j, fit, whereP⟩
      exact outside ⟨8+j, by change j < 8 at fit; omega,
        by simpa only [BitVec.ofNat_add, BitVec.add_assoc] using whereP⟩

private theorem WriteEffect.keeps {scope : BorrowScope} (effect : WriteEffect) {m n : Mem}
    (same : KeepsBorrowed scope m.read n.read) :
    KeepsBorrowed scope (effect.apply m).read (effect.apply n).read := by
  cases effect with
  | scalar effect => exact effect.keeps same
  | vector base v =>
    exact MemoryEffect.keeps (effect := .write .q (base + 8) ((v >>> 64).setWidth 64))
      (MemoryEffect.keeps (effect := .write .q base (v.setWidth 64)) same)

def SafeEffect (s : Cpu) (i : Instr) (data : List DataAccess) : Prop :=
  platformState (step i s) = platformState s ∧
  ∀ m, ReadsAgree data s.mem m →
    ∃ effect : WriteEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := m} = {step i s with mem := effect.apply m}

structure FetchSite (scope : BorrowScope) (s : Cpu) (i : Instr) where
  decoder : Array UInt8 → Option Instr
  text : List (Array UInt8)
  base : Val
  owned : ∀ j < byteLength text, scope.protected (base + BitVec.ofNat 64 j)
  decoded : fetch decoder text base s = some i

inductive Replay (scope : BorrowScope) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Replay scope s [] s
  | step {s out : Cpu} {i : Instr} {data : List DataAccess} {events : List Event}
      (site : FetchSite scope s i) (live : s.ms = none) (effects : SafeEffect s i data)
      (allowed : CallAccess scope (ReportedAccess s.rip i data))
      (tail : Replay scope (X86.step i s) events out) :
      Replay scope s ((s.rip, i, data) :: events) out

inductive Schedule {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : Schedule env tick s [] s
  | step {tick : Nat} {s out : Cpu} {i : Instr} {data : List DataAccess} {events : List Event}
      (site : FetchSite scope {s with mem := env.memory tick s} i) (live : s.ms = none)
      (platform : platformState (X86.step i {s with mem := env.memory tick s}) = platformState s)
      (allowed : CallAccess scope (ReportedAccess s.rip i data))
      (raceFree : ¬DataRace (ReportedAccess s.rip i data) (env.event tick s))
      (tail : Schedule env (tick + 1) (X86.step i {s with mem := env.memory tick s}) events out) :
      Schedule env tick s ((s.rip, i, data) :: events) out

theorem Replay.ofSign {scope s t events}
    (run : Crypto.Ed25519.Sign.X86_64.Replay scope s events t) : Replay scope s events t := by
  induction run with
  | nil => exact .nil _
  | step site live effect access _ ih =>
    exact .step ⟨site.decoder, site.text, site.base, site.owned, site.decoded⟩ live
      ⟨platform_of_sign effect.1, fun m same => by
        obtain ⟨changeMem, touched, serial, overlay⟩ := effect.2 m same
        exact ⟨.scalar changeMem, touched, serial, overlay⟩⟩ access ih

theorem Replay.append {scope s t u xs ys} (left : Replay scope s xs t)
    (right : Replay scope t ys u) : Replay scope s (xs ++ ys) u := by
  induction left with
  | nil => exact right
  | step site live effects allowed _ ih => exact .step site live effects allowed (ih right)

theorem Schedule.append {scope} {env : Environment scope} {tick s t u xs ys}
    (left : Schedule env tick s xs t) (right : Schedule env (tick + xs.length) t ys u) :
    Schedule env tick s (xs ++ ys) u := by
  induction left with
  | nil => exact right
  | step site live platform allowed raceFree _ ih =>
    refine .step site live platform allowed raceFree (ih ?_)
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using right

theorem Schedule.accesses {scope} {env : Environment scope} {tick s t events}
    (run : Schedule env tick s events t) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | nil => simp
  | step _ _ _ access _ _ ih =>
    intro e member
    exact (List.mem_cons.mp member).elim (fun eq => eq ▸ access) (ih e)

theorem Schedule.platform {scope} {env : Environment scope} {tick s t events}
    (run : Schedule env tick s events t) : platformState t = platformState s := by
  induction run with
  | nil => rfl
  | step _ _ same _ _ _ ih => exact ih.trans same

theorem Replay.frameOutside {scope s t events} (run : Replay scope s events t)
    (p : Val) (outside : ∀ e ∈ events, ¬ObservedByte e.2.2 true p) :
    t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step before out i data events site live effects allowed tail ih =>
    obtain ⟨effect, writes, serial, _⟩ := effects.2 before.mem (fun _ _ => rfl)
    rw [ih (fun e member => outside e (List.mem_cons_of_mem _ member)), serial]
    exact effect.frame _ _ (fun hit => outside _ List.mem_cons_self (writes p hit))

theorem Replay.accesses {scope s t events} (run : Replay scope s events t) :
    ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  induction run with
  | nil => simp
  | step _ _ _ access _ ih =>
    intro e member
    exact (List.mem_cons.mp member).elim (fun eq => eq ▸ access) (ih e)

theorem Replay.frame {scope s t events} (run : Replay scope s events t)
    (p : Val) (outside : ¬scope.exclusive p) : t.mem.read p = s.mem.read p :=
  run.frameOutside p (fun e member hit => outside ((run.accesses e member).2.1 p hit))

theorem Replay.scheduled {scope s t events} (run : Replay scope s events t)
    (env : Environment scope) (tick : Nat) (m : Mem)
    (held : KeepsBorrowed scope s.mem.read m.read) :
    ∃ final, Schedule env tick {s with mem := m} events {t with mem := final} ∧
      KeepsBorrowed scope t.mem.read final.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, held⟩
  | @step s out i data events site live effects access tail ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before := held.trans (env.keeps tick current)
    have reads : ReadsAgree data s.mem incoming := fun p hp => before p (access.1 p (.inr hp))
    obtain ⟨effect, _, serial, actual⟩ := effects.2 incoming reads
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [serial]
      exact effect.keeps before
    obtain ⟨final, replay, retained⟩ := ih (tick + 1) _ after
    have fetched : FetchSite scope {current with mem := incoming} i :=
      ⟨site.decoder, site.text, site.base, site.owned,
        (fetch_agrees before site.owned).trans site.decoded⟩
    have safe := borrow_accesses_race_free _ _ _ access (env.permitted tick current)
    have platform : platformState (X86.step i {current with mem := incoming}) = platformState current := by
      change platformState (X86.step i {s with mem := incoming}) = platformState s
      rw [actual]
      exact effects.1
    refine ⟨final, .step fetched live platform access safe ?_, retained⟩
    change Schedule env (tick + 1) (X86.step i {s with mem := incoming}) events {out with mem := final}
    rw [actual]
    exact replay

end Crypto.Ed25519.Verify.X86_64.Native
