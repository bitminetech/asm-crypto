import Proofs.Secp256k1Verify.X86Products

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

attribute [local irreducible] initialCells scalarStep inverse quotient doubleProduct

structure Prepared (base : BitVec 64) (a : Authority) (s : Cpu) (r z e : Nat) (q : PointMul.Point) : Prop where
  cursor : ScalarCursor base a 0 s (initialCells r z e (valuesAt (byteView s.mem) (s.regs.get .rsp)))
  gen : Coordinates (byteView s.mem) (s.regs.get .rsp + 96#64) generator
  peer : Coordinates (byteView s.mem) (s.regs.get .rsp + 0#64) q
  residue : (readLimbs (byteView s.mem) (s.regs.get .rsp + 544#64)).value = r

structure ComparedInput (base : BitVec 64) (a : Authority) (s t : Cpu) (r y : Nat) : Prop where
  context : PointContext base a (t.regs.get .rsp) t
  value : (readLimbs (byteView t.mem) (t.regs.get .rsp + 480#64)).value = y
  residue : (readLimbs (byteView t.mem) (t.regs.get .rsp + 544#64)).value = r
  pc : t.rip = base + 987#64
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  pool : t.regs.get .r15 = s.regs.get .r15
  output : t.regs.get .rbx = s.regs.get .rbx
  flag : t.regs.get .rbp = s.regs.get .rbp
  direction : t.flags.df = s.flags.df
  stable : Stable (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920

inductive Calculation (base : BitVec 64) (a : Authority) (s : Cpu) (r z e : Nat) (q : PointMul.Point) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | run {u v first second}
      (fields : ScalarRun base a (List.finRange 8) s (initialCells r z e (valuesAt (byteView s.mem) (s.regs.get .rsp))) first u)
      (points : PointPath base a u (quotient e (inverse z)) (quotient r (inverse z)) q second v)
      (result : ComparedInput base a s v r (doubleProduct (quotient e (inverse z)) (quotient r (inverse z)) q)) :
      Calculation base a s r z e q (first ++ second) v

variable {base a b s t u v r z e q}

theorem Prepared.products (p : Prepared base a s r z e q)
    (fields : ScalarEnd base a s u ((List.finRange 8).foldl scalarStep (initialCells r z e (valuesAt (byteView s.mem) (s.regs.get .rsp))))) :
    Products base a u (quotient e (inverse z)) (quotient r (inverse z)) q := by
  refine ⟨fields.cursor.context.point,fields.cursor.pc,fields.cursor.live,?_,?_,fields.value.1,fields.value.2⟩
  · rw [fields.stack]
    exact fields.update.point 96 (by decide) (by decide) p.gen
  · rw [fields.stack]
    exact fields.update.point 0 (by decide) (by decide) p.peer

theorem Prepared.finish (p : Prepared base a s r z e q)
    (fields : ScalarEnd base a s u ((List.finRange 8).foldl scalarStep (initialCells r z e (valuesAt (byteView s.mem) (s.regs.get .rsp)))))
    {events} (points : PointPath base a u (quotient e (inverse z)) (quotient r (inverse z)) q events v) :
    ComparedInput base a s v r (doubleProduct (quotient e (inverse z)) (quotient r (inverse z)) q) := by
  have endp := (p.products fields).endState points
  refine ⟨endp.context,endp.value,?_,endp.pc,endp.live,endp.stack.trans fields.stack,
    endp.pool.trans fields.pool,endp.output.trans fields.output,endp.flag.trans fields.valid,
    endp.direction.trans fields.direction,?_⟩
  · rw [endp.stack,endp.update.word 544 (by decide) (by decide),fields.stack,
      fields.update.word 544 (by decide) (by decide),p.residue]
  · have same : Stable (byteView u.mem) (byteView v.mem) (u.regs.get .rsp) 920 := endp.update.outside
    rw [fields.stack] at same
    exact Stable.trans fields.update.outside same

theorem Prepared.paired {r₂ z₂ e₂ q₂} (p : Prepared base a s r z e q)
    (d : Prepared base b t r₂ z₂ e₂ q₂) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (pool : s.regs.get .r15 = t.regs.get .r15) :
    ∃ u v events, Calculation base a s r z e q events u ∧ Calculation base b t r₂ z₂ e₂ q₂ events v := by
  obtain ⟨_,_,_,l,k,left,right⟩ := ScalarCursor.sequence scalar_order p.cursor d.cursor stack pool
  obtain ⟨_,_,_,h,g⟩ := (p.products left).paired (d.products right)
    (left.stack.trans (stack.trans right.stack.symm))
  exact ⟨_,_,_,.run l h (p.finish left h),.run k g (d.finish right g)⟩

end Crypto.Secp256k1.Verify.X86_64
