import Proofs.BlsFinalExponentiation.X86Step

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsFp12Mul (element values isCanonical toFp12)
open EthLib.Cryptography.Bls (finalExponentiation)

def legal (st : Stage) := decide (st.call ≤ 458)

theorem valid_stages : stages.all legal = true := by decide +kernel

variable [FeatureProfile] {x y : Cpu} {a b : Authority} {sp : Val} {l : Layout} {s t : Cpu}

theorem checked_stages (x y : Cpu) (a b : Authority) (sp : Val) (pc : x.rip = y.rip) (valid : l.Valid)
    {start : Nat} {xs : List Stage} (code : checkStages hasADX start xs = true) (ok : xs.all legal = true) :
    Checked (lane x a sp l valid) (lane y b sp l valid) start xs 463 := by
  induction xs generalizing start with
  | nil =>
    simp only [checkStages,beq_iff_eq] at code
    subst start
    exact .endAt _
  | cons step rest ih =>
    simp only [checkStages,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at code
    simp only [List.all_cons,Bool.and_eq_true,legal,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨rfl,stride⟩,next⟩,args⟩,jump⟩,tail⟩ := code
    exact .cons (step_pair x y a b sp pc valid stride next args jump ok.1) (ih tail ok.2)

def bodyBound := (stages.map (fun st => (arguments st.site).length + 1 + childBudget st.site.op)).sum

structure Complete (start : Cpu) (a : Authority) (sp : Val) (l : Layout) (s t : Cpu) (events : List Event) : Prop where
  path : Path start a s events t
  cursor : Cursor start a sp l 463 t
  frame : Frame l s t
  result : values (byteView t.mem) l.result = reference (element (byteView s.mem) l.input)

theorem body_pair (left : Cursor x a sp l 52 s) (right : Cursor y b sp l 52 t) (pc : x.rip = y.rip)
    (u : isCanonical (byteView s.mem) l.input) (v : isCanonical (byteView t.mem) l.input) :
    ∃ f g events, events.length ≤ bodyBound ∧ Complete x a sp l s f events ∧ Complete y b sp l t g events := by
  have valid := left.resources.valid
  have code := checked_stages x y a b sp pc valid (fragments hasADX).2.2.2.1 valid_stages
  have schedule (q : Cpu) : Schedule (initial (toFp12 (element (byteView q.mem) l.input))) (stages.map Stage.site)
      (finalExponentiation (toFp12 (element (byteView q.mem) l.input))) := by
    rw [plan_sites]
    exact plan_correct _
  obtain ⟨f,g,e,count,h,k⟩ := stages_pair (s := s) (t := t) code left right
    (initial_holds l _ u) (initial_holds l _ v) (schedule s) (schedule t)
  exact ⟨f,g,e,count,⟨h.path,h.live,h.frame,h.result⟩,⟨k.path,k.live,k.frame,k.result⟩⟩

end Crypto.BlsFinalExponentiation.X86_64
