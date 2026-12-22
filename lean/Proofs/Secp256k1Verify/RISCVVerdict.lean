import Proofs.Secp256k1Verify.RISCVBudget
import Proofs.Secp256k1Verify.Check

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Sign (order bit64)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

attribute [local irreducible] runOps observations quotient doubleProduct inverse

structure Verdict (base : BitVec 64) (s t : CPU) (b : Bool) : Prop where
  pc : t.pc = base + 1806#64
  flag : t.reg 21 = bit64 b
  stack : t.reg 2 = s.reg 2
  output : t.reg 20 = s.reg 20

  same : Stable s.mem t.mem (s.reg 2) 992
  context : PointContext base (t.reg 2) t

structure Accepted (base : BitVec 64) (s : CPU) (e r z : Nat) (q : PointMul.Point) : Prop where
  prepared : Prepared base s r z (e % order) q
  rValid : 0 < r ∧ r < order
  sValid : 0 < z ∧ z ≤ order / 2

inductive ArithmeticPath (base : BitVec 64) (s : CPU) (e r z : Nat) (q : PointMul.Point) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | done {u events} (body : Calculation base s r z (e % order) q events u)
      (start : CompareStart base u)
      (post : Verdict base s (runOps checkX u) (check q e r z)) :
      ArithmeticPath base s e r z q (events ++ observations checkX u) (runOps checkX u)

variable {base s t e r z q events}

theorem Calculation.compared (p : Calculation base s r z e q events t) :
    ComparedInput base s t r (doubleProduct (quotient e (inverse z)) (quotient r (inverse z)) q) := by
  cases p with
  | run _ _ result => exact result

theorem Accepted.start (h : Accepted base s e r z q)
    (p : Calculation base s r z (e % order) q events t) : CompareStart base t :=
  p.compared.start h.prepared.cursor.context

theorem Accepted.verdict (h : Accepted base s e r z q)
    (p : Calculation base s r z (e % order) q events t) :
    Verdict base s (runOps checkX t) (check q e r z) := by
  have v := p.compared
  have c := (h.start p).checked
  refine ⟨?_,?_,c.stack.trans v.stack,c.output.trans v.output,?_,?_⟩
  · rw [c.pc,v.pc,BitVec.add_assoc];rfl
  · rw [c.flag,v.value,v.residue,check,if_pos h.rValid,if_pos h.sValid]
  · rw [c.memory]
    exact v.stable
  · rw [c.stack]
    apply v.context.transfer
    · rw [c.memory]; exact Stable.refl _ _ _
    · rw [c.memory]; exact v.context.mul.window

theorem Accepted.paired {e₂ r₂ z₂ q₂} (h : Accepted base s e r z q)
    (g : Accepted base t e₂ r₂ z₂ q₂)
    (stack : s.reg 2 = t.reg 2) (pool : s.reg 25 = t.reg 25) :
    ∃ u v trace, ArithmeticPath base s e r z q trace u ∧ ArithmeticPath base t e₂ r₂ z₂ q₂ trace v := by
  obtain ⟨l,k,ev,p,d⟩ := h.prepared.paired g.prepared stack pool
  have one := h.start p
  have two := g.start d
  have eq := one.paired two (p.compared.stack.trans (stack.trans d.compared.stack.symm))
    (p.compared.pool.trans (pool.trans d.compared.pool.symm))
  refine ⟨runOps checkX l,runOps checkX k,_,.done p one (h.verdict p),?_⟩
  rw [eq]
  exact .done d two (g.verdict d)

theorem ArithmeticPath.cost (p : ArithmeticPath base s e r z q events t) : events.length ≤ 21116200 := by
  cases p with
  | done body _ _ =>
    rw [List.length_append,PointMul.RISCV64.observations_length]
    exact Nat.add_le_add body.cost (by decide +kernel : checkX.length ≤ 72)

end Crypto.Secp256k1.Verify.RISCV64
