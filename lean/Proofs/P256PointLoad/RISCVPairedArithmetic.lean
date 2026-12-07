import Proofs.P256PointLoad.RISCVPairedPrefix
import Proofs.P256PointLoad.RISCVCopyTiming

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.PointLoad.ARM64 (SlotValues plan fieldValue valueOf setSlot)

set_option maxRecDepth 21000
set_option maxHeartbeats 11000000

structure PairedArithmetic {base : Addr} (a b : Invocation base) (s t : CPU)
    (known : SlotValues) (trace : List (List Access)) : Prop where
  left : Native a a.cpu trace s
  right : Native b b.cpu trace t
  engA : Engine a s
  engB : Engine b t
  slotsA : (workAt a.cpu).Holds s.mem known
  slotsB : (workAt b.cpu).Holds t.mem known

theorem paired_call {base : Addr} {a b : Invocation base} {s t : CPU} {known : SlotValues} {trace}
    (same : SamePublic a b) (phase : PairedArithmetic a b s t known trace) (i : Fin 9)
    (pcA : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) (pcB : t.pc = base + BitVec.ofNat 64 (argumentOffset i))
    {x y : Nat} (left : valueOf known (plan i).lhs = some x) (right : valueOf known (plan i).rhs = some y) :
    ∃ outA outB,
      outA.pc = base + BitVec.ofNat 64 (linkOffset i) ∧ outB.pc = base + BitVec.ofNat 64 (linkOffset i) ∧
      PairedArithmetic a b outA outB
        (setSlot known (plan i).target (fieldValue (plan i).operation prime x y)) (trace ++ fieldTrace i s) := by
  obtain ⟨outA, runA, nextA, engA, knownA⟩ :=
    planned_call_observed phase.left phase.engA phase.slotsA i pcA left right
  obtain ⟨outB, runB, nextB, engB, knownB⟩ :=
    planned_call_observed phase.right phase.engB phase.slotsB i pcB left right
  have data := call_public i (same.addresses phase.engA phase.engB (pcA.trans pcB.symm)) pcA pcB
  exact ⟨outA, outB, nextA, nextB, ⟨phase.left.append runA, phase.right.append (data.symm ▸ runB),
    engA, engB, knownA, knownB⟩⟩

theorem paired_copy {base : Addr} {a b : Invocation base} {s t : CPU} {known : SlotValues} {trace}
    (same : SamePublic a b) (phase : PairedArithmetic a b s t known trace)
    (pcA : s.pc = base + 0x346#64) (pcB : t.pc = base + 0x346#64) :
    let outA := execute copyOne s
    let outB := execute copyOne t
    outA.pc = base + 0x366#64 ∧ outB.pc = base + 0x366#64 ∧
    PairedArithmetic a b outA outB (setSlot known .pointZ (montgomery 1)) (trace ++ oneTrace s) := by
  obtain ⟨runA, engineA, nextA, knownA⟩ := take_copy_observed phase.left phase.engA phase.slotsA pcA
  obtain ⟨runB, engineB, nextB, knownB⟩ := take_copy_observed phase.right phase.engB phase.slotsB pcB
  have data := copy_public (same.addresses phase.engA phase.engB (pcA.trans pcB.symm))
  exact ⟨nextA, nextB, ⟨phase.left.append runA, phase.right.append (data.symm ▸ runB),
    engineA, engineB, knownA, knownB⟩⟩

theorem paired_compute {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : CPU} {trace} (phase : PairedArithmetic a b s t (parsedSlots a) trace)
    (pcA : s.pc = base + 808#64) (pcB : t.pc = base + 808#64) (budget : trace.length ≤ 300) :
    let x := coordinateNumber a.cpu.mem (inputAt a.cpu).base false
    let y := coordinateNumber a.cpu.mem (inputAt a.cpu).base true
    ∃ events outA outB, Native a a.cpu events outA ∧ Native b b.cpu events outB ∧ Engine a outA ∧ Engine b outB ∧
      outA.pc = base + 964#64 ∧ outB.pc = base + 964#64 ∧
      (workAt a.cpu).Computed outA.mem x y ∧ (workAt b.cpu).Computed outB.mem x y ∧ events.length ≤ 2577 := by
  let x := coordinateNumber a.cpu.mem (inputAt a.cpu).base false
  let y := coordinateNumber a.cpu.mem (inputAt a.cpu).base true
  let r2 := Crypto.P256.ModMul.radix ^ 2 % prime
  let xM := fieldValue .mul prime x r2
  let yM := fieldValue .mul prime y r2
  let xSquared := fieldValue .mul prime xM xM
  let xCubed := fieldValue .mul prime xSquared xM
  let twiceX := fieldValue .add prime xM xM
  let threeX := fieldValue .add prime twiceX xM
  let difference := fieldValue .sub prime xCubed threeX
  obtain ⟨_, _, pcA0, pcB0, paired0⟩ :=
    paired_call same phase 0 pcA pcB (x := x) (y := r2) rfl rfl
  obtain ⟨_, _, pcA1, pcB1, paired1⟩ :=
    paired_call same paired0 1 pcA0 pcB0 (x := y) (y := r2) rfl rfl
  obtain ⟨pcAZ, pcBZ, pairedZ⟩ := paired_copy same paired1 pcA1 pcB1
  obtain ⟨_, _, pcA2, pcB2, paired2⟩ :=
    paired_call same pairedZ 2 pcAZ pcBZ (x := xM) (y := xM) rfl rfl
  obtain ⟨_, _, pcA3, pcB3, paired3⟩ :=
    paired_call same paired2 3 pcA2 pcB2 (x := xSquared) (y := xM) rfl rfl
  obtain ⟨_, _, pcA4, pcB4, paired4⟩ :=
    paired_call same paired3 4 pcA3 pcB3 (x := xM) (y := xM) rfl rfl
  obtain ⟨_, _, pcA5, pcB5, paired5⟩ :=
    paired_call same paired4 5 pcA4 pcB4 (x := twiceX) (y := xM) rfl rfl
  obtain ⟨_, _, pcA6, pcB6, paired6⟩ :=
    paired_call same paired5 6 pcA5 pcB5 (x := xCubed) (y := threeX) rfl rfl
  obtain ⟨_, _, pcA7, pcB7, paired7⟩ :=
    paired_call same paired6 7 pcA6 pcB6 (x := difference) (y := montgomery coefficient) rfl rfl
  obtain ⟨_, _, pcA8, pcB8, paired8⟩ :=
    paired_call same paired7 8 pcA7 pcB7 (x := yM) (y := yM) rfl rfl

  have arithmetic : 300 + 8 + ((callPath 0).length + (fieldCode (operationAt 0)).length) + ((callPath 1).length + (fieldCode (operationAt 1)).length) + ((callPath 2).length + (fieldCode (operationAt 2)).length) + ((callPath 3).length + (fieldCode (operationAt 3)).length) + ((callPath 4).length + (fieldCode (operationAt 4)).length) + ((callPath 5).length + (fieldCode (operationAt 5)).length) + ((callPath 6).length + (fieldCode (operationAt 6)).length) + ((callPath 7).length + (fieldCode (operationAt 7)).length) + ((callPath 8).length + (fieldCode (operationAt 8)).length) ≤ 2577 :=
    by decide +kernel
  refine ⟨_, _, _, paired8.left, paired8.right, paired8.engA, paired8.engB, pcA8, pcB8, ?_, ?_, ?_⟩
  · exact ⟨(paired8.slotsA .pointX xM rfl).1.trans (montgomery_encode x),
      (paired8.slotsA .pointY yM rfl).1.trans (montgomery_encode y),
      (paired8.slotsA .pointZ (montgomery 1) rfl).1,
      (paired8.slotsA .temporary (squareForCheck y) rfl).1, (paired8.slotsA .localX (rhsForCheck x) rfl).1⟩
  · exact ⟨(paired8.slotsB .pointX xM rfl).1.trans (montgomery_encode x),
      (paired8.slotsB .pointY yM rfl).1.trans (montgomery_encode y),
      (paired8.slotsB .pointZ (montgomery 1) rfl).1,
      (paired8.slotsB .temporary (squareForCheck y) rfl).1, (paired8.slotsB .localX (rhsForCheck x) rfl).1⟩
  · simp only [List.length_append, field_trace_length, one_trace_length]
    omega

end Crypto.P256.PointLoad.RISCV64
