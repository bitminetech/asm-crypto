import Proofs.BlsMiller.Callees

set_option autoImplicit false
namespace Crypto.BlsMiller

/-- These constraints are checked on the actual call-site tables, including
    the smaller workspace on the addition path. -/
def Stage.allowed (s : Stage) (adding : Bool) :=
  s.fresh && (!adding || decide (s.out ≠ .w7 ∧ s.op ≠ .add))

theorem Stage.output_fits {s : Stage} {l : Layout}
    (ok : s.allowed l.addition = true) : l.fits s.out := by
  have fresh : s.fresh = true := (Bool.and_eq_true _ _).mp ok |>.1
  rw [Stage.fresh, decide_eq_true_eq] at fresh
  have size : l.addition = true → s.out ≠ .w7 := by
    intro h
    simp only [Stage.allowed, h, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at ok
    exact ok.2.1
  have x := fresh.2.2.1
  have y := fresh.2.2.2
  generalize s.out = k at x y size ⊢
  cases k <;> cases ha : l.addition <;>
    simp [Layout.fits, Layout.bank, Slot.bank, Slot.index, ha] at x y size ⊢

theorem Stage.ports {s : Stage} {l : Layout} {m : Arm64.Memory}
    (ok : s.allowed l.addition = true) (v : l.Valid) (operands : Operands l s m) :
    Ports l s := by
  have fresh : s.fresh = true := (Bool.and_eq_true _ _).mp ok |>.1
  exact operands.ports v fresh (output_fits ok)

theorem Stage.no_add {s : Stage} (ok : s.allowed true = true) : s.op ≠ .add := by
  simp only [Stage.allowed, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.2.2

#print axioms Stage.output_fits
#print axioms Stage.ports
#print axioms Stage.no_add

end Crypto.BlsMiller
