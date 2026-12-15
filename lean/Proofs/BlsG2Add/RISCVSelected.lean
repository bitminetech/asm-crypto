import Proofs.BlsG2Add.RISCVSelectionPath
import Proofs.BlsG2Add.RISCVFillNative
import Proofs.BlsG2Add.RISCVDoublingCall

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Baseline (Region)
open Crypto.BlsG2Double (pointRegion pointValue)
open Crypto.BlsG2Double.RISCV64 (loop loopEvents read_slice)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

theorem generic_slice (s : CPU) : pointRegion (genericBase (layout s)) = slice (stackRegion s) 2224 288 := by
  change Region.mk (s.reg 2#5-1168#64+768#64) 288 = Region.mk (s.reg 2#5-2624#64+2224#64) 288
  apply congrArg (fun addr => Region.mk addr 288)
  bv_omega

private theorem select_resources {base : Addr} (c : Invocation base) {s t : CPU} (fill : Filled c s t) :
    SelectReady t ∧
    (∀ r ∈ readRegisters, ∀ i : Fin 36, (Access.read (t.reg r+BitVec.ofNat 64 (8 * i.val)) .double).permitted t.mem = true) ∧
    (∀ i : Fin 36, (Access.write (t.reg 19#5+BitVec.ofNat 64 (8 * i.val)) .double).permitted t.mem = true) := by
  have dst : t.reg 19#5 = (layout c.cpu).destination := fill.ready.output
  have first : t.reg 9#5 = (layout c.cpu).first := fill.ready.first
  have second : t.reg 18#5 = (layout c.cpu).second := fill.ready.second
  have inside (r : Reg) (present : r ∈ ([24,29,28] : List Reg)) (p : Addr) :
      (pointRegion (t.reg r)).Contains p → (stackRegion c.cpu).Contains p := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at present
    rcases present with rfl | rfl | rfl
    · rw [show t.reg 24 = _ from fill.infinityPointer]; exact infinity_inside c p
    · rw [show t.reg 29 = _ from fill.doublePointer,show pointRegion (layout c.cpu).work = doubleRegion c.cpu from rfl,double_output_slice]
      exact slice_inside _ _ _ c.stackValid (by change 1744 ≤ 2624; decide) (by decide) p
    · rw [show t.reg 28 = _ from fill.genericPointer,show (layout c.cpu).work+768#64 = genericBase (layout c.cpu) from rfl,generic_slice]
      exact slice_inside _ _ _ c.stackValid (by change 2512 ≤ 2624; decide) (by decide) p
  refine ⟨⟨dst.symm ▸ c.outputValid,?_,?_,fill.count⟩,?_,?_⟩
  · intro r present
    simp only [readRegisters,List.mem_cons,List.mem_nil_iff,or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl
    · rw [show t.reg 24 = _ from fill.infinityPointer]; exact infinity_valid c
    · rw [show t.reg 29 = _ from fill.doublePointer,show pointRegion (layout c.cpu).work = doubleRegion c.cpu from rfl,double_output_slice]
      exact slice_valid _ _ _ c.stackValid (by change 1744 ≤ 2624; decide) (by decide)
    · rw [show t.reg 28 = _ from fill.genericPointer,show (layout c.cpu).work+768#64 = genericBase (layout c.cpu) from rfl,generic_slice]
      exact slice_valid _ _ _ c.stackValid (by change 2512 ≤ 2624; decide) (by decide)
    · rw [show t.reg 9 = _ from first]; exact c.sourceValid false
    · rw [show t.reg 18 = _ from second]; exact c.sourceValid true
  · intro r present
    rw [dst]
    simp only [readRegisters,List.mem_cons,List.mem_nil_iff,or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl
    · exact .inr fun p hit => c.stackOutput p ⟨inside 24 (by decide) p hit.2,hit.1⟩
    · exact .inr fun p hit => c.stackOutput p ⟨inside 29 (by decide) p hit.2,hit.1⟩
    · exact .inr fun p hit => c.stackOutput p ⟨inside 28 (by decide) p hit.2,hit.1⟩
    · rw [show t.reg 9 = _ from first]; exact Or.inr (c.disjoint false)
    · rw [show t.reg 18 = _ from second]; exact Or.inr (c.disjoint true)
  · intro r present i
    apply fill.ready.grants
    have lane (h : ReadWindow (pointRegion (t.reg r)) c.cpu.mem) :
        (Access.read (t.reg r+BitVec.ofNat 64 (8 * i.val)) .double).permitted c.cpu.mem = true :=
      h _ (by omega) (by change _ ≤ 288; have := i.isLt; omega)
    apply lane
    simp only [readRegisters,List.mem_cons,List.mem_nil_iff,or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl
    · rw [show t.reg 24 = _ from fill.infinityPointer,infinity_slice]
      exact read_slice c.readStack 1744 288 (by decide) (by change 2032 ≤ 2624; decide)
    · rw [show t.reg 29 = _ from fill.doublePointer,show pointRegion (layout c.cpu).work = doubleRegion c.cpu from rfl,double_output_slice]
      exact read_slice c.readStack 1456 288 (by decide) (by change 1744 ≤ 2624; decide)
    · rw [show t.reg 28 = _ from fill.genericPointer,show (layout c.cpu).work+768#64 = genericBase (layout c.cpu) from rfl,generic_slice]
      exact read_slice c.readStack 2224 288 (by decide) (by change 2512 ≤ 2624; decide)
    · rw [show t.reg 9 = _ from first]; exact c.readSource false
    · rw [show t.reg 18 = _ from second]; exact c.readSource true
  · intro i
    rw [dst]
    exact fill.ready.grants _ (c.writeOutput _ (by omega) (by change _ ≤ 288; have := i.isLt; omega))

def selectedCPU (s : CPU) := loop selectCycle 36 s

structure SelectedResult {base : Addr} (c : Invocation base) (s out : CPU)
    (pZero qZero sameX sameY : Bool) : Prop where
  pc : out.pc = c.cpu.pc+660#64
  stack : out.reg 2#5 = (layout c.cpu).work
  value : pointValue out.mem (layout c.cpu).destination =
    select pZero qZero sameX sameY (pointValue s.mem (layout c.cpu).first) (pointValue s.mem (layout c.cpu).second)
      (pointValue s.mem (layout c.cpu).work) (pointValue s.mem (genericBase (layout c.cpu)))
  outside : ∀ p, ¬(pointRegion (layout c.cpu).destination).Contains p → out.mem.cells p = s.mem.cells p

attribute [local irreducible] loop

theorem select_native {base : Addr} (c : Invocation base) {s t : CPU} (fill : Filled c s t)
    (pZero qZero sameX sameY : Bool)
    (pMask : s.reg 22#5 = mask pZero) (qMask : s.reg 23#5 = mask qZero)
    (xMask : s.reg 20#5 = mask sameX) (yMask : s.reg 21#5 = mask sameY) :
    Path c.cpu t (loopEvents selectCycle t 36) (selectedCPU t) ∧
      SelectedResult c t (selectedCPU t) pZero qZero sameX sameY := by
  obtain ⟨ready,read,write⟩ := select_resources c fill
  have run := select_path fill.ready.placed fill.ready.pc exact_local_sites.2.2.2.2.2.2.2.2.2.1 ready read write 36 (by decide)
  have done := select_loop t ready 36 (by decide)
  have first : t.reg 9#5 = (layout c.cpu).first := fill.ready.first
  have second : t.reg 18#5 = (layout c.cpu).second := fill.ready.second
  have dst : t.reg 19#5 = (layout c.cpu).destination := fill.ready.output
  refine ⟨run,⟨?_,(done.masks 2#5 (by decide)).trans fill.ready.stack,?_,?_⟩⟩
  · change (loop selectCycle 36 t).pc = _
    rw [done.pc,if_pos rfl,fill.ready.pc,BitVec.add_assoc]
    rfl
  · have notX : ~~~(mask sameX) = mask (!sameX) := by cases sameX <;> decide
    apply output_selected (inf := infinityAddr c.cpu) fill.value
    intro i
    have same := select_words t ready i
    rw [dst] at same
    change wordAt (loop selectCycle 36 t).mem (layout c.cpu).destination i.val = _
    rw [same]
    unfold selectedAt selectedWord
    simp only [first,second,fill.infinityPointer,fill.doublePointer,fill.genericPointer,
      fill.doubleMask,fill.genericMask,fill.firstMask,fill.secondMask,pMask,qMask,xMask,yMask,
      wordAt,genericBase,chooseWord,notX]
  · intro p away
    have no : ¬(pointRegion (t.reg 19#5)).Contains p := by rw [dst]; exact away
    change (loop selectCycle 36 t).mem.cells p = t.mem.cells p
    exact selected_exterior t ready p no

end Crypto.BlsG2Add.RISCV64
