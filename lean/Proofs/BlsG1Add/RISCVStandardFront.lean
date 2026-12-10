import Proofs.BlsG1Add.RISCVStandardCalls
import Proofs.BlsG1Add.StandardRepresentation
import Proofs.BlsG1Add.Predicates

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64 (capture)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.BlsG1Double (pointRegion pointValue readPoint)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def firstPoint (s : CPU) := readPoint s.mem (layout s).first
def secondPoint (s : CPU) := readPoint s.mem (layout s).second

structure FrontTranscript {base : Addr} (c : Invocation base) (out : CPU) (events : List (List Access)) : Prop where
  stages : ∃ (arithmetic after entry : CPU) (work doubleTrace : List (List Access))
    (child : BlsG1Double.Standard.RISCV64.Invocation (Image.double.addr c.cpu)) (small : CPU),
    StagesWalk c.cpu sites (captured c.cpu) work arithmetic ∧ AtWrapper c.cpu arithmetic 372 ∧
    entry = execute enterDoubleCode arithmetic ∧ AtDouble c entry ∧
    child.cpu = BlsFp6Mul.RISCV64.view (nestedScope entry) entry ∧
    BlsG1Double.Standard.RISCV64.Transcript child small doubleTrace ∧ DoubleDone c entry after ∧
    out = selectorBody (execute enterSelectCode after) ∧
    events = observations (aesOps capture) c.cpu ++ work ++ observations (aesOps enterDoubleCode) arithmetic ++
      doubleTrace ++ (observations (aesOps enterSelectCode) after ++
        observations (aesOps selectorEntryCode) (execute enterSelectCode after))

structure Front {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  ready : AtSelector c s
  permissions : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true
  first : readPoint s.mem (layout c.cpu).first = firstPoint c.cpu
  second : readPoint s.mem (layout c.cpu).second = secondPoint c.cpu
  doubled : pointValue s.mem ((layout c.cpu).work+288#64) = BlsG1Double.reference (firstPoint c.cpu)
  work : ∃ calculated,
    observed calculated = some
      (BlsFp6Mul.fromFp (project (BlsG1Double.decode (firstPoint c.cpu)) (BlsG1Double.decode (secondPoint c.cpu))).u1,
       BlsFp6Mul.fromFp (project (BlsG1Double.decode (firstPoint c.cpu)) (BlsG1Double.decode (secondPoint c.cpu))).u2,
       BlsFp6Mul.fromFp (project (BlsG1Double.decode (firstPoint c.cpu)) (BlsG1Double.decode (secondPoint c.cpu))).s1,
       BlsFp6Mul.fromFp (project (BlsG1Double.decode (firstPoint c.cpu)) (BlsG1Double.decode (secondPoint c.cpu))).s2,
       BlsFp6Mul.fromFp (polynomial (BlsG1Double.decode (firstPoint c.cpu)) (BlsG1Double.decode (secondPoint c.cpu))).x,
       BlsFp6Mul.fromFp (polynomial (BlsG1Double.decode (firstPoint c.cpu)) (BlsG1Double.decode (secondPoint c.cpu))).y,
       BlsFp6Mul.fromFp (polynomial (BlsG1Double.decode (firstPoint c.cpu)) (BlsG1Double.decode (secondPoint c.cpu))).z) ∧
    ∀ (i : Fin 15) (v : Nat), calculated i = some v → (i.val < 6 ∨ 9 ≤ i.val) →
      temporaryValue (layout c.cpu) s.mem i = v
  saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (savedMemory c.cpu).cells p
  exterior : ∀ p, ¬(stackRegion c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p
  one : (readWords s.mem (oneRegion c.cpu).base).value = 2^384%modulus

theorem point_agrees (a b : Arm64.Memory) (p : Addr) (valid : (pointRegion p).Valid)
    (same : ∀ x, (pointRegion p).Contains x → a.cells x = b.cells x) :
    pointValue a p = pointValue b p := by
  have field (i : Fin 3) : BlsFp2Mul.fieldValue a (p+BitVec.ofNat 64 (48 * (Fin.val i))) =
      BlsFp2Mul.fieldValue b (p+BitVec.ofNat 64 (48 * (Fin.val i))) := by
    have bound : 48 * (Fin.val i)+48 ≤ 144 := by have := i.isLt; omega
    apply congrArg Crypto.BlsFpNeg.Words.value
    apply read_field_agree _ (slice_valid _ _ _ valid bound (by decide))
    intro x hit
    exact same x (slice_inside _ _ _ valid bound (by decide) x hit)
  have low := field 0
  change BlsFp2Mul.fieldValue a (p+0#64) = BlsFp2Mul.fieldValue b (p+0#64) at low
  rw [BitVec.add_zero] at low
  exact Prod.ext low (Prod.ext (field 1) (field 2))

private theorem same_point (m n : Crypto.RISCV64.Memory) (address : Addr)
    (valid : (pointRegion address).Valid)
    (same : ∀ p, (pointRegion address).Contains p → m.cells p = n.cells p) :
    readPoint m address = readPoint n address := by
  have v := point_agrees m n address valid same
  have x := words_injective (congrArg Prod.fst v)
  have y := words_injective (congrArg (fun t : Nat × Nat × Nat => t.2.1) v)
  have z := words_injective (congrArg (fun t : Nat × Nat × Nat => t.2.2) v)
  unfold readPoint
  rw [x,y,z]

private theorem point_slot (s : CPU) :
    pointRegion ((layout s).work+288#64) = slice (stackRegion s) 960 144 := by
  have addr (x : Addr) : x-832#64+288#64 = x-1504#64+960#64 := by bv_omega
  exact congrArg (fun p => Crypto.Baseline.Region.mk p 144) (addr (s.reg 2))

theorem run_front {base : Addr} (c : Invocation base) :
    ∃ s events, Path c.cpu c.cpu events s ∧ Front c s ∧ FrontTranscript c s events := by
  obtain ⟨values, plan, observedValue⟩ := calculated (layout c.cpu) c.cpu.mem c.canonical
  obtain ⟨start, ready, view⟩ := capture_path c
  obtain ⟨arith, work, workPath, stages, atDouble, display, wrote⟩ :=
    run_plan c exact_sites (by decide +kernel) ready view (c.canonical false) (c.canonical true)
      (by intro i n h; cases h) (exact_plan.symm ▸ plan)
  have head := start.append workPath
  have canonical (i : Fin 3) : inputValue (layout c.cpu) arith.mem false i < modulus := by
    rw [display.first]
    exact c.canonical false i
  obtain ⟨call, entered⟩ := enter_double c atDouble (fun a h => head.keeps_grant a h) canonical
  let entry := execute enterDoubleCode arith
  obtain ⟨after, deepTrace, deep, doubled, child, small, childEq, transcript⟩ := run_double c entered
  obtain ⟨toSelect, selected, installed⟩ := enter_select c doubled (deep.keeps_placed entered.placed)
  let s := selectorBody (execute enterSelectCode after)
  have before : entry.mem = arith.mem := by
    have state : entry.mem = arith.mem := entered_memory arith
    exact state
  have afterPlan (p : Addr) (low : ¬(layout c.cpu).spill.Contains p) (high : ¬(workRegion (layout c.cpu)).Contains p) :
      arith.mem.cells p = (captured c.cpu).mem.cells p := wrote.outside (layout_valid c) p low high
  have exterior (p : Addr) (outside : ¬(stackRegion c.cpu).Contains p) : s.mem.cells p = c.cpu.mem.cells p := by
    rw [show s.mem = after.mem from installed,
      doubled.frame p
        (fun hit => outside (slice_inside _ 0 672 c.stackValid (by change 672 ≤ 1504; decide) (by decide) p hit))
        (fun hit => outside (slice_inside _ 960 144 c.stackValid (by change 1104 ≤ 1504; decide) (by decide) p
          (point_slot c.cpu ▸ hit))), before,
      afterPlan p (fun hit => outside (spill_inside c p hit)) (fun hit => outside (work_inside c p hit))]
    exact capture_outside c p (fun hit => outside (saved_inside c p hit))
  have original (side : Bool) :
      readPoint s.mem (source (layout c.cpu) side) = readPoint c.cpu.mem (source (layout c.cpu) side) := by
    apply same_point _ _ _ (c.sourceValid side)
    exact fun p h => exterior p (fun g => c.stackSource side p ⟨g,h⟩)
  have oldFirst : readPoint entry.mem (layout c.cpu).first = firstPoint c.cpu := by
    rw [before]
    apply same_point _ _ _ (c.sourceValid false)
    intro p hit
    have out : ¬(stackRegion c.cpu).Contains p := fun h => c.stackSource false p ⟨h,hit⟩
    exact (afterPlan p (fun h => out (spill_inside c p h)) (fun h => out (work_inside c p h))).trans
      (capture_outside c p (fun h => out (saved_inside c p h)))
  have cumulative := ((head.append call).append deep).append toSelect
  have saved (p : Addr) (hit : (savedArea c.cpu).Contains p) : s.mem.cells p = (savedMemory c.cpu).cells p := by
    have h : (slice (stackRegion c.cpu) 1392 112).Contains p := hit
    have awayStack : ¬(slice (stackRegion c.cpu) 0 672).Contains p := fun g =>
      slices_disjoint _ 0 672 1392 112 c.stackValid (by decide) (by change 1504 ≤ 1504; decide)
        (by decide) (by decide) p ⟨g,h⟩
    have awayResult : ¬(pointRegion ((layout c.cpu).work+288#64)).Contains p := by
      rw [point_slot]
      exact fun g => slices_disjoint _ 960 144 1392 112 c.stackValid (by decide) (by change 1504 ≤ 1504; decide)
        (by decide) (by decide) p ⟨g,h⟩
    rw [show s.mem = after.mem from installed, doubled.frame p awayStack awayResult,before,
      afterPlan p (fun g => saved_away_spill c p ⟨hit,g⟩) (fun g => saved_away_work c p ⟨hit,g⟩),
      capture_memory]
  have survived (i : Fin 15) (v : Nat) (here : values i = some v) (outside : i.val < 6 ∨ 9 ≤ i.val) :
      temporaryValue (layout c.cpu) s.mem i = v := by
    rw [← display.initialized i v here, show s.mem = after.mem from installed]
    apply congrArg Words.value
    apply read_field_agree _ (workSlot_valid (layout_valid c) i)
    intro p hit
    have region : (slice (stackRegion c.cpu) (672+48 * (Fin.val i)) 48).Contains p := by
      have eq : workSlot (layout c.cpu) i = slice (stackRegion c.cpu) (672+48 * (Fin.val i)) 48 := by
        unfold workSlot
        rw [work_slice]
        simp [slice,BitVec.ofNat_add,BitVec.add_assoc]
      exact eq ▸ hit
    have fit := i.isLt
    have stack : ¬(slice (stackRegion c.cpu) 0 672).Contains p := fun g =>
      slices_disjoint _ 0 672 (672+48 * (Fin.val i)) 48 c.stackValid (by omega) (by change _ ≤ 1504; omega)
        (by decide) (by decide) p ⟨g,region⟩
    have result : ¬(pointRegion ((layout c.cpu).work+288#64)).Contains p := by
      rw [point_slot]
      rcases outside with a | b
      · exact fun g => slices_disjoint _ (672+48 * (Fin.val i)) 48 960 144 c.stackValid (by omega)
          (by change _ ≤ 1504; decide) (by decide) (by decide) p ⟨region,g⟩
      · exact fun g => slices_disjoint _ 960 144 (672+48 * (Fin.val i)) 48 c.stackValid (by omega)
          (by change _ ≤ 1504; omega) (by decide) (by decide) p ⟨g,region⟩
    rw [doubled.frame p stack result,before]
  have one : (readWords s.mem (oneRegion c.cpu).base).value = 2^384%modulus := by
    rw [← c.oneMatches]
    apply congrArg Words.value
    exact read_field_agree _ c.oneValid (fun p hit => exterior p (fun g => c.stackOne p ⟨g,hit⟩))
  have validDouble : pointValue s.mem ((layout c.cpu).work+288#64) = BlsG1Double.reference (firstPoint c.cpu) := by
    rw [show s.mem = after.mem from installed,doubled.value,oldFirst]
  refine ⟨s,_,cumulative,⟨selected,fun a h => cumulative.keeps_grant a h,original false,original true,
    validDouble,⟨values,observedValue,survived⟩,saved,exterior,one⟩,
    ⟨arith,after,entry,work,deepTrace,child,small,stages,atDouble,rfl,entered,childEq,transcript,doubled,rfl,rfl⟩⟩

end Crypto.BlsG1Add.Standard.RISCV64
