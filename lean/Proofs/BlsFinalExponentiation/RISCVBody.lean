import Proofs.BlsFinalExponentiation.RISCVLane

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation)
open Crypto.BlsFp12Mul (element values isCanonical toFp12)
open EthLib.Cryptography.Bls (finalExponentiation)

def legal (st : Stage) := checked st && decide (st.next % 2 = 0)

theorem valid_stages : stages.all legal = true := by decide +kernel

variable {x y : CPU} {a b : BorrowScope} {sp : Addr} {l : Layout} {s t : CPU}

theorem checked_stages (x y : CPU) (a b : BorrowScope) (sp : Addr) (pc : x.pc = y.pc) (valid : l.Valid)
    {start : Nat} {xs : List Stage} (code : checkStages start xs = true) (ok : xs.all legal = true) :
    Checked (lane x a sp l valid) (lane y b sp l valid) start xs 310 := by
  induction xs generalizing start with
  | nil =>
    simp only [checkStages,beq_iff_eq] at code
    subst start
    exact .endAt _
  | cons step rest ih =>
    simp only [checkStages,Bool.and_eq_true,beq_iff_eq] at code
    simp only [List.all_cons,Bool.and_eq_true,legal,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨rfl,stride⟩,next⟩,args⟩,tail⟩ := code
    exact .cons (step_pair x y a b sp pc valid stride next args ok.1.1 ok.1.2) (ih tail ok.2)

def bodyBound := (stages.map (fun st => (segment st).length + childBudget st.site.op)).sum

structure Complete (start : CPU) (a : BorrowScope) (sp : Addr) (l : Layout) (s t : CPU) (events : List (List Observation)) : Prop where
  path : Path start a s events t
  cursor : Cursor start a sp l 310 t
  frame : Frame l s t
  result : values t.mem l.result = reference (element s.mem l.input)

theorem body_pair (left : Cursor x a sp l 62 s) (right : Cursor y b sp l 62 t) (pc : x.pc = y.pc)
    (u : isCanonical s.mem l.input) (v : isCanonical t.mem l.input) :
    ∃ f g events, events.length ≤ bodyBound ∧ Complete x a sp l s f events ∧ Complete y b sp l t g events := by
  have valid := left.resources.valid
  have code := checked_stages x y a b sp pc valid fragments.2.2.2.1 valid_stages
  have schedule (q : CPU) : Schedule (initial (toFp12 (element q.mem l.input))) (stages.map Stage.site)
      (finalExponentiation (toFp12 (element q.mem l.input))) := by
    rw [plan_sites]
    exact plan_correct _
  obtain ⟨f,g,e,count,h,k⟩ := stages_pair (s := s) (t := t) code left right
    (initial_holds l _ u) (initial_holds l _ v) (schedule s) (schedule t)
  exact ⟨f,g,e,count,⟨h.path,h.live,h.frame,h.result⟩,⟨k.path,k.live,k.frame,k.result⟩⟩

end Crypto.BlsFinalExponentiation.RISCV64
