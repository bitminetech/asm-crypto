import Proofs.BlsFinalExponentiation.Transfer

namespace Crypto.BlsFinalExponentiation

open Crypto.BlsFp12Mul (values fromFp12)
open EthLib.Cryptography.Bls (Fp12)

/-- A call site starts at the first argument setup instruction. The checked
    control flow supplies both the offset of the call and its return PC. -/
structure Stage where
  site : Site
  start : Nat
  call : Nat
  next : Nat
  deriving DecidableEq

/-- The implementation of a single call supplies the exact child result,
    the outside-memory frame and the machine-specific register frame. -/
structure Effect (l : Layout) (s : Site) (m n : Arm64.Memory) : Prop where
  written : values n (s.dst.address l) = s.expected l m
  outside : ∀ p, ¬l.child.Contains p → ¬(s.dst.region l).Contains p → n.cells p = m.cells p

variable {CPU Event : Type}

structure Machine (CPU Event : Type) where
  memory : CPU → Arm64.Memory
  run : CPU → List Event → CPU → Prop
  append : ∀ {s t u a b}, run s a t → run t b u → run s (a ++ b) u
  cost : Stage → Nat

structure Lane (M : Machine CPU Event) where
  layout : Layout
  fits : layout.Valid
  cursor : Nat → CPU → Prop
  idle : ∀ {pc s}, cursor pc s → M.run s [] s
  frame : CPU → CPU → Prop
  refl : ∀ s, frame s s
  trans : ∀ {s t u}, frame s t → frame t u → frame s u

variable {M N : Machine CPU Event}

structure One (l : Lane M) (step : Stage) (s t : CPU) (events : List Event) : Prop where
  path : M.run s events t
  live : l.cursor step.next t
  frame : l.frame s t
  effect : Effect l.layout step.site (M.memory s) (M.memory t)

def PairStep (a : Lane M) (b : Lane N) (step : Stage) : Prop :=
  ∀ s t, a.cursor step.start s → b.cursor step.start t →
    step.site.Inputs a.layout (M.memory s) → step.site.Inputs b.layout (N.memory t) →
    ∃ outL outR events, events.length ≤ M.cost step ∧
      One a step s outL events ∧ One b step t outR events

inductive Checked (a : Lane M) (b : Lane N) : Nat → List Stage → Nat → Prop where
  | endAt (pc) : Checked a b pc [] pc
  | cons {step rest stop} (ok : PairStep a b step) (tail : Checked a b step.next rest stop) :
      Checked a b step.start (step :: rest) stop

structure Finish (a : Lane M) (stop : Nat) (s t : CPU) (events : List Event) (x : Fp12) : Prop where
  path : M.run s events t
  live : a.cursor stop t
  frame : a.frame s t
  result : values (M.memory t) a.layout.result = fromFp12 x

theorem stages_pair {a : Lane M} {b : Lane N} {pc stop : Nat} {stages : List Stage}
    (checked : Checked a b pc stages stop)
    {s t : CPU} (l : a.cursor pc s) (r : b.cursor pc t)
    {v w : Values} (hv : Holds a.layout (M.memory s) v) (hw : Holds b.layout (N.memory t) w)
    {x y : Fp12} (left : Schedule v (stages.map Stage.site) x) (right : Schedule w (stages.map Stage.site) y) :
    ∃ outL outR events, events.length ≤ (stages.map M.cost).sum ∧
      Finish a stop s outL events x ∧ Finish b stop t outR events y := by
  induction checked generalizing s t v w with
  | endAt pc =>
    cases left with
    | done hx =>
      cases right with
      | done hy =>
        exact ⟨s,t,[],Nat.le_refl _,
          ⟨a.idle l,l,a.refl s,by simpa using hv .result _ hx⟩,
          ⟨b.idle r,r,b.refl t,by simpa using hw .result _ hy⟩⟩
  | @cons step rest stop ok tail ih =>
    cases left with
    | next hl sl =>
      cases right with
      | next hr sr =>
        obtain ⟨m,n,first,count,u,z⟩ := ok s t l r (hv.inputs hl) (hw.inputs hr)
        have leftValues := hv.transfer a.fits hl u.effect.written u.effect.outside
        have rightValues := hw.transfer b.fits hr z.effect.written z.effect.outside
        obtain ⟨outL,outR,last,budget,doneL,doneR⟩ := ih u.live z.live leftValues rightValues sl sr
        exact ⟨outL,outR,first ++ last,by rw [List.length_append, List.map_cons, List.sum_cons]; exact Nat.add_le_add count budget,
          ⟨M.append u.path doneL.path,doneL.live,a.trans u.frame doneL.frame,doneL.result⟩,
          ⟨N.append z.path doneR.path,doneR.live,b.trans z.frame doneR.frame,doneR.result⟩⟩

end Crypto.BlsFinalExponentiation
