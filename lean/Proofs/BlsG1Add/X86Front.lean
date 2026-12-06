import Proofs.BlsG1Add.X86Calls
import Proofs.BlsG1Add.Representation
import Proofs.BlsG1Add.Predicates

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsG1Double (pointRegion pointValue readPoint)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def firstPoint (s : Cpu) := readPoint (byteView s.mem) (layout s).first
def secondPoint (s : Cpu) := readPoint (byteView s.mem) (layout s).second

structure FrontTranscript {base : Val} (c : Invocation base) (out : Cpu) (events : List Event) : Prop where
  stages : ∃ (arithmetic after entry : Cpu) (work dcall doubleTrace scall : List Event)
    (child : BlsG1Double.X86_64.Invocation (Image.double.address base)),
    StagesWalk c sites (captured c.cpu) work arithmetic ∧ AtWrapper c arithmetic 781 ∧
    entry = installed base x86DoubleDelta 792 (execute doubleArgs arithmetic) ∧
    DoubleArrival c entry ∧ child.cpu = entry ∧ BlsG1Double.X86_64.Transcript child after doubleTrace ∧
    DoubleDone c entry after ∧
    out = installed base x86SelectDelta 806 (execute selectArgs after) ∧
    dcall = wrapperEvents doubleArgs arithmetic ++
      [((execute doubleArgs arithmetic).rip,doubleCall,[⟨true,(execute doubleArgs arithmetic).regs.get .rsp-8#64,8⟩])] ∧
    scall = wrapperEvents selectArgs after ++
      [((execute selectArgs after).rip,selectCall,[⟨true,(execute selectArgs after).regs.get .rsp-8#64,8⟩])] ∧
    events = wrapperEvents capture c.cpu ++ work ++ dcall ++ doubleTrace ++ scall

structure Front {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  ready : SelectArrival c s
  first : readPoint (byteView s.mem) (layout c.cpu).first = firstPoint c.cpu
  second : readPoint (byteView s.mem) (layout c.cpu).second = secondPoint c.cpu
  doubled : pointValue (byteView s.mem) ((layout c.cpu).work+288#64) = BlsG1Double.reference (firstPoint c.cpu)
  work : ∃ calculated,
    observed calculated = some
      (BlsFp6Mul.fromFp (project (BlsG1Double.decode (firstPoint c.cpu)) (BlsG1Double.decode (secondPoint c.cpu))).u1,
       BlsFp6Mul.fromFp (project (BlsG1Double.decode (firstPoint c.cpu)) (BlsG1Double.decode (secondPoint c.cpu))).u2,
       BlsFp6Mul.fromFp (project (BlsG1Double.decode (firstPoint c.cpu)) (BlsG1Double.decode (secondPoint c.cpu))).s1,
       BlsFp6Mul.fromFp (project (BlsG1Double.decode (firstPoint c.cpu)) (BlsG1Double.decode (secondPoint c.cpu))).s2,
       BlsFp6Mul.fromFp (polynomial (BlsG1Double.decode (firstPoint c.cpu)) (BlsG1Double.decode (secondPoint c.cpu))).x,
       BlsFp6Mul.fromFp (polynomial (BlsG1Double.decode (firstPoint c.cpu)) (BlsG1Double.decode (secondPoint c.cpu))).y,
       BlsFp6Mul.fromFp (polynomial (BlsG1Double.decode (firstPoint c.cpu)) (BlsG1Double.decode (secondPoint c.cpu))).z) ∧
    ∀ (i : Fin 15) (v : Nat), calculated i = some v → (Fin.val i < 6 ∨ 9 ≤ Fin.val i) →
      temporaryValue (layout c.cpu) (byteView s.mem) i = v
  saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.read p = (pushedMemory c.cpu 6).read p
  exterior : ∀ p, ¬(stackRegion c.cpu).Contains p → s.mem.read p = c.cpu.mem.read p
  one : (readWords (byteView s.mem) (oneRegion base).base).value = 2^384%modulus

theorem point_agrees (a b : Arm64.Memory) (p : Val) (valid : (pointRegion p).Valid)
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

private theorem same_point (m n : Arm64.Memory) (address : Val)
    (valid : (pointRegion address).Valid)
    (same : ∀ p, (pointRegion address).Contains p → m.cells p = n.cells p) :
    readPoint m address = readPoint n address := by
  have v := point_agrees m n address valid same
  have x := words_injective (congrArg Prod.fst v)
  have y := words_injective (congrArg (fun t : Nat × Nat × Nat => t.2.1) v)
  have z := words_injective (congrArg (fun t : Nat × Nat × Nat => t.2.2) v)
  unfold readPoint
  rw [x,y,z]

private theorem point_slot (s : Cpu) :
    pointRegion ((layout s).work+288#64) = slice (stackRegion s) 896 144 := by
  have addr (x : Val) : x-776#64+288#64 = x-1384#64+896#64 := by bv_omega
  exact congrArg (fun p => Crypto.Baseline.Region.mk p 144) (addr (s.regs.get .rsp))

private theorem one_valid {base : Val} (c : Invocation base) : (oneRegion base).Valid :=
  slice_valid _ 56 48 c.poolValid (by change 104 ≤ 104; decide) (by decide)

private theorem one_inside {base : Val} (c : Invocation base) (p : Val) (h : (oneRegion base).Contains p) :
    (poolRegion base).Contains p :=
  slice_inside _ 56 48 c.poolValid (by change 104 ≤ 104; decide) (by decide) p h

private theorem call_frame {base : Val} (c : Invocation base) {pre post : Cpu} {site : Nat}
    (memory : post.mem = pre.mem.writeSize .q (callSlot c.cpu).base (resume base site))
    (p : Val) (away : ¬(layout c.cpu).spill.Contains p) : post.mem.read p = pre.mem.read p := by
  have hold := enter_frame c memory p away
  exact (congrArg Prod.snd (Option.some.inj hold))

attribute [local irreducible] execute installed captured

theorem run_front {base : Val} (c : Invocation base) :
    ∃ s events, LinkedReplay (family base) c.authority c.cpu events s ∧ Front c s ∧ FrontTranscript c s events := by
  obtain ⟨values, plan, observedValue⟩ := calculated (layout c.cpu) (byteView c.cpu.mem) c.canonicalInput
  obtain ⟨cap, start, _, rfl, ready, view⟩ := start c
  obtain ⟨arith, work, workPath, stages, atDouble, display, wrote⟩ :=
    run_plan c full_sites (fun _ h => h) ready view (c.canonicalInput false) (c.canonicalInput true)
      (by intro i n h; cases h) (same_stages.symm ▸ plan)
  have head := start.append workPath
  have canonical (i : Fin 3) : inputValue (layout c.cpu) (byteView arith.mem) false i < modulus := by
    rw [display.first]
    exact c.canonicalInput false i
  obtain ⟨dc, call, entered, fr, se, dest, before, namedDouble⟩ := enter_double c atDouble canonical
  let entry := installed base x86DoubleDelta 792 (execute doubleArgs arith)
  obtain ⟨after, deepTrace, deep, doubled, child, childEq, transcript⟩ := run_double c entered
  have aFirst : after.regs.get .rbx = (layout c.cpu).first :=
    doubled.first.trans (fr.trans atDouble.ready.pointers.first)
  have aSecond : after.regs.get .rbp = (layout c.cpu).second :=
    doubled.second.trans (se.trans atDouble.ready.pointers.second)
  have aDest : after.regs.get .r12 = (layout c.cpu).destination :=
    doubled.output.trans (dest.trans atDouble.ready.pointers.destination)
  obtain ⟨sc, toSelect, selected, installedMem, namedSelect⟩ :=
    enter_select c doubled aFirst aSecond aDest (entered.placed.after deep c.codeRights)
  let s := installed base x86SelectDelta 806 (execute selectArgs after)
  have cFrame (p : Val) (away : ¬(layout c.cpu).spill.Contains p) : entry.mem.read p = arith.mem.read p :=
    call_frame c before p away
  have sFrame (p : Val) (away : ¬(layout c.cpu).spill.Contains p) : s.mem.read p = after.mem.read p :=
    call_frame c installedMem p away
  have afterPlan (p : Val) (low : ¬(layout c.cpu).spill.Contains p) (high : ¬(workRegion (layout c.cpu)).Contains p) :
      arith.mem.read p = (captured c.cpu).mem.read p := by
    have h := wrote.outside (layout_valid c) p low high
    exact (congrArg Prod.snd (Option.some.inj h))
  have exterior (p : Val) (outside : ¬(stackRegion c.cpu).Contains p) : s.mem.read p = c.cpu.mem.read p := by
    have away : ¬(layout c.cpu).spill.Contains p := fun hit => outside (spill_inside c p hit)
    rw [sFrame p away, doubled.frame p
        (fun hit => outside (slice_inside _ 0 600 c.stackValid (by change 600 ≤ 1384; decide) (by decide) p hit))
        (fun hit => outside (slice_inside _ 896 144 c.stackValid (by change 1040 ≤ 1384; decide) (by decide) p
          (point_slot c.cpu ▸ hit))), cFrame p away,
      afterPlan p (fun hit => outside (spill_inside c p hit)) (fun hit => outside (work_inside c p hit))]
    exact capture_outside c p (fun hit => outside (saved_inside c p hit))
  have original (side : Bool) :
      readPoint (byteView s.mem) (source (layout c.cpu) side) = readPoint (byteView c.cpu.mem) (source (layout c.cpu) side) := by
    apply same_point _ _ _ (c.sourceValid side)
    intro p h
    simp only [byteView,Arm64.Memory.ofFn]
    rw [exterior p (fun g => c.stackSource side p ⟨g,h⟩)]
  have oldFirst : readPoint (byteView entry.mem) (layout c.cpu).first = firstPoint c.cpu := by
    apply same_point _ _ _ (c.sourceValid false)
    intro p hit
    simp only [byteView,Arm64.Memory.ofFn]
    have out : ¬(stackRegion c.cpu).Contains p := fun h => c.stackSource false p ⟨h,hit⟩
    have away : ¬(layout c.cpu).spill.Contains p := fun h => out (spill_inside c p h)
    rw [cFrame p away,afterPlan p away (fun h => out (work_inside c p h)),
      capture_outside c p (fun h => out (saved_inside c p h))]
  have cumulative := ((head.append call).append deep).append toSelect
  have saved (p : Val) (hit : (savedArea c.cpu).Contains p) : s.mem.read p = (pushedMemory c.cpu 6).read p := by
    have h : (slice (stackRegion c.cpu) 1336 48).Contains p := hit
    have awayStack : ¬(slice (stackRegion c.cpu) 0 600).Contains p := fun g =>
      slices_disjoint _ 0 600 1336 48 c.stackValid (by decide) (by change 1384 ≤ 1384; decide)
        (by decide) (by decide) p ⟨g,h⟩
    have awayResult : ¬(pointRegion ((layout c.cpu).work+288#64)).Contains p := by
      rw [point_slot]
      exact fun g => slices_disjoint _ 896 144 1336 48 c.stackValid (by decide) (by change 1384 ≤ 1384; decide)
        (by decide) (by decide) p ⟨g,h⟩
    have away : ¬(layout c.cpu).spill.Contains p := fun g => saved_spill c p ⟨g,hit⟩
    rw [sFrame p away,doubled.frame p awayStack awayResult,cFrame p away,
      afterPlan p away (fun g => saved_work c p ⟨g,hit⟩)]
    rw [captured,(capture_effect c.cpu c.live).memory]
  have survived (i : Fin 15) (v : Nat) (here : values i = some v) (outside : Fin.val i < 6 ∨ 9 ≤ Fin.val i) :
      temporaryValue (layout c.cpu) (byteView s.mem) i = v := by
    rw [← display.initialized i v here]
    apply congrArg Words.value
    apply read_field_agree _ (workSlot_valid (layout_valid c) i)
    intro p hit
    have region : (slice (stackRegion c.cpu) (608+48 * (Fin.val i)) 48).Contains p := by
      have eq : workSlot (layout c.cpu) i = slice (stackRegion c.cpu) (608+48 * (Fin.val i)) 48 := by
        unfold workSlot
        rw [work_slice]
        simp [slice,BitVec.ofNat_add,BitVec.add_assoc]
      exact eq ▸ hit
    have fit := i.isLt
    have stack : ¬(slice (stackRegion c.cpu) 0 600).Contains p := fun g =>
      slices_disjoint _ 0 600 (608+48 * (Fin.val i)) 48 c.stackValid (by omega) (by change _ ≤ 1384; omega)
        (by decide) (by decide) p ⟨g,region⟩
    have result : ¬(pointRegion ((layout c.cpu).work+288#64)).Contains p := by
      rw [point_slot]
      rcases outside with a | b
      · exact fun g => slices_disjoint _ (608+48 * (Fin.val i)) 48 896 144 c.stackValid (by omega)
          (by change _ ≤ 1384; decide) (by decide) (by decide) p ⟨region,g⟩
      · exact fun g => slices_disjoint _ 896 144 (608+48 * (Fin.val i)) 48 c.stackValid (by omega)
          (by change _ ≤ 1384; omega) (by decide) (by decide) p ⟨g,region⟩
    simp only [byteView,Arm64.Memory.ofFn]
    have away : ¬(layout c.cpu).spill.Contains p := fun h =>
      (layout_valid c).spillWork p ⟨h,workSlot_inside (layout_valid c) i p hit⟩
    rw [sFrame p away,doubled.frame p stack result,cFrame p away]
  have one : (readWords (byteView s.mem) (oneRegion base).base).value = 2^384%modulus := by
    rw [← c.oneMatches]
    apply congrArg Words.value
    apply read_field_agree _ (one_valid c)
    exact fun p hit => by
      simp only [byteView,Arm64.Memory.ofFn]
      rw [exterior p (fun g => c.stackPool p ⟨g,one_inside c p hit⟩)]
  have validDouble : pointValue (byteView s.mem) ((layout c.cpu).work+288#64) = BlsG1Double.reference (firstPoint c.cpu) := by
    have matchPoint : pointValue (byteView s.mem) ((layout c.cpu).work+288#64) =
        pointValue (byteView after.mem) ((layout c.cpu).work+288#64) := by
      have valid : (pointRegion ((layout c.cpu).work+288#64)).Valid := by
        rw [point_slot]
        exact slice_valid _ _ _ c.stackValid (by change 1040 ≤ 1384; decide) (by decide)
      apply point_agrees _ _ _ valid
      intro p h
      simp only [byteView,Arm64.Memory.ofFn]
      have away : ¬(layout c.cpu).spill.Contains p := by
        rw [spill_slice]
        rw [point_slot] at h
        exact fun z => slices_disjoint _ 544 64 896 144 c.stackValid (by decide)
          (by change 1040 ≤ 1384; decide) (by decide) (by decide) p ⟨z,h⟩
      rw [sFrame p away]
    rw [matchPoint,doubled.value,oldFirst]
  refine ⟨s,_,cumulative,⟨selected,original false,original true,
    validDouble,⟨values,observedValue,survived⟩,saved,exterior,one⟩,
    ⟨arith,after,entry,work,dc,deepTrace,sc,child,stages,atDouble,rfl,entered,childEq,transcript,doubled,rfl,
      namedDouble,namedSelect,rfl⟩⟩

end Crypto.BlsG1Add.X86_64
