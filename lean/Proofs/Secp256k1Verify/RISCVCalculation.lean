import Proofs.Secp256k1Verify.RISCVProducts

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

attribute [local irreducible] initialCells scalarStep inverse quotient doubleProduct

structure Prepared (base : BitVec 64) (s : CPU) (r z e : Nat) (q : PointMul.Point) : Prop where
  cursor : ScalarCursor base 0 s (initialCells r z e (valuesAt s.mem (s.reg 2)))
  gen : Coordinates s.mem (s.reg 2 + 96#64) generator
  peer : Coordinates s.mem (s.reg 2 + 0#64) q
  residue : (readLimbs s.mem (s.reg 2 + 544#64)).value = r

structure ComparedInput (base : BitVec 64) (s t : CPU) (r y : Nat) : Prop where
  context : PointContext base (t.reg 2) t
  value : (readLimbs t.mem (t.reg 2 + 480#64)).value = y
  residue : (readLimbs t.mem (t.reg 2 + 544#64)).value = r
  pc : t.pc = base + 1618#64
  stack : t.reg 2 = s.reg 2
  pool : t.reg 25 = s.reg 25
  output : t.reg 20 = s.reg 20
  flag : t.reg 21 = s.reg 21
  stable : Stable s.mem t.mem (s.reg 2) 992

inductive Calculation (base : BitVec 64) (s : CPU) (r z e : Nat) (q : PointMul.Point) :
    List (List Crypto.RISCV64.Access) → CPU → Prop where
  | run {u v first second}
      (fields : ScalarRun base (List.finRange 8) s (initialCells r z e (valuesAt s.mem (s.reg 2))) first u)
      (points : PointPath base u (quotient e (inverse z)) (quotient r (inverse z)) q second v)
      (result : ComparedInput base s v r (doubleProduct (quotient e (inverse z)) (quotient r (inverse z)) q)) :
      Calculation base s r z e q (first ++ second) v

variable {base s t u v r z e q}

theorem Prepared.products (p : Prepared base s r z e q)
    (fields : ScalarEnd base s u ((List.finRange 8).foldl scalarStep (initialCells r z e (valuesAt s.mem (s.reg 2))))) :
    Products base u (quotient e (inverse z)) (quotient r (inverse z)) q := by
  refine ⟨fields.cursor.context.point,fields.cursor.pc,?_,?_,fields.value.1,fields.value.2⟩
  · rw [fields.stack]
    exact fields.update.point 96 (by decide) (by decide) p.gen
  · rw [fields.stack]
    exact fields.update.point 0 (by decide) (by decide) p.peer

theorem Prepared.finish (p : Prepared base s r z e q)
    (fields : ScalarEnd base s u ((List.finRange 8).foldl scalarStep (initialCells r z e (valuesAt s.mem (s.reg 2)))))
    {events} (points : PointPath base u (quotient e (inverse z)) (quotient r (inverse z)) q events v) :
    ComparedInput base s v r (doubleProduct (quotient e (inverse z)) (quotient r (inverse z)) q) := by
  have endp := (p.products fields).endState points
  refine ⟨endp.context,endp.value,?_,endp.pc,endp.stack.trans fields.stack,
    endp.pool.trans fields.pool,endp.output.trans fields.winner,endp.flag.trans fields.counter,
    ?_⟩
  · rw [endp.stack,endp.update.word 544 (by decide) (by decide),fields.stack,
      fields.update.word 544 (by decide) (by decide),p.residue]
  · have same : Stable u.mem v.mem (u.reg 2) 992 := endp.update.outside
    rw [fields.stack] at same
    exact Stable.trans fields.update.outside same

theorem Prepared.paired {r₂ z₂ e₂ q₂} (p : Prepared base s r z e q)
    (d : Prepared base t r₂ z₂ e₂ q₂) (stack : s.reg 2 = t.reg 2)
    (pool : s.reg 25 = t.reg 25) :
    ∃ u v events, Calculation base s r z e q events u ∧ Calculation base t r₂ z₂ e₂ q₂ events v := by
  obtain ⟨_,_,_,l,k,left,right⟩ := ScalarCursor.sequence scalar_order p.cursor d.cursor stack pool
  obtain ⟨_,_,_,h,g⟩ := (p.products left).paired (d.products right)
    (left.stack.trans (stack.trans right.stack.symm))
  exact ⟨_,_,_,.run l h (p.finish left h),.run k g (d.finish right g)⟩

end Crypto.Secp256k1.Verify.RISCV64
