import Proofs.X86_64.FieldReplay

namespace Crypto.Ed25519.Sign.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess platformState ReadsAgree MemoryEffect ObservedByte)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (fetch fetch_agrees)

def SafeEffect (s : Cpu) (i : Instr) (data : List DataAccess) : Prop :=
  platformState (step i s) = platformState s ∧
  ∀ m, ReadsAgree data s.mem m →
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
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

theorem Replay.frame {scope s t events} (run : Replay scope s events t)
    (p : Val) (outside : ¬scope.exclusive p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step before out i data events site live effects allowed tail ih =>
    obtain ⟨effect, writes, serial, _⟩ := effects.2 before.mem (fun _ _ => rfl)
    rw [ih, serial]
    exact effect.frame _ _ (fun hit => outside (allowed.2.1 p (writes p hit)))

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

end Crypto.Ed25519.Sign.X86_64
