import Proofs.P256PointLoad.X86PairedPrefix
import Proofs.P256PointLoad.X86CopyOne
import Proofs.P256PointLoad.X86FieldTiming

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.ARM64 (SlotValues plan fieldValue valueOf setSlot)

set_option maxRecDepth 21000
set_option maxHeartbeats 11000000

structure PairedArithmetic {base : Val} (a b : Invocation base) (s t : Cpu)
    (known : SlotValues) (trace : List Event) : Prop where
  left : LinkedReplay (family base) a.authority a.cpu trace s
  right : LinkedReplay (family base) b.authority b.cpu trace t
  engA : Engine a s
  engB : Engine b t
  slotsA : (workAt a.cpu).Holds (byteView s.mem) known
  slotsB : (workAt b.cpu).Holds (byteView t.mem) known

theorem paired_call {base : Val} {a b : Invocation base} {s t : Cpu} {known : SlotValues} {trace}
    (same : SamePublic a b) (phase : PairedArithmetic a b s t known trace) (i : Fin 9)
    (pcA : s.rip = base + BitVec.ofNat 64 (argumentOffset i)) (pcB : t.rip = base + BitVec.ofNat 64 (argumentOffset i))
    {x y : Nat} (left : valueOf known (plan i).lhs = some x) (right : valueOf known (plan i).rhs = some y) :
    ∃ outA outB,
      outA.rip = base + BitVec.ofNat 64 (linkOffset i) ∧ outB.rip = base + BitVec.ofNat 64 (linkOffset i) ∧
      PairedArithmetic a b outA outB
        (setSlot known (plan i).target (fieldValue (plan i).operation prime x y)) (trace ++ fieldTrace i s) := by
  obtain ⟨outA, runA, nextA, engA, knownA, childA⟩ :=
    planned_call_observed phase.left phase.engA phase.slotsA i pcA left right
  obtain ⟨outB, runB, nextB, engB, knownB, childB⟩ :=
    planned_call_observed phase.right phase.engB phase.slotsB i pcB left right
  have data := call_public i phase.engA phase.engB (same.addresses phase.engA phase.engB (pcA.trans pcB.symm))
    pcA pcB childA childB
  exact ⟨outA, outB, nextA, nextB, ⟨phase.left.append runA, phase.right.append (data.symm ▸ runB),
    engA, engB, knownA, knownB⟩⟩

theorem paired_copy {base : Val} {a b : Invocation base} {s t : Cpu} {known : SlotValues} {trace}
    (same : SamePublic a b) (phase : PairedArithmetic a b s t known trace)
    (pcA : s.rip = base + 0x100#64) (pcB : t.rip = base + 0x100#64) :
    let outA := execute copyOne s
    let outB := execute copyOne t
    outA.rip = base + 0x120#64 ∧ outB.rip = base + 0x120#64 ∧
    PairedArithmetic a b outA outB (setSlot known .pointZ (montgomery 1)) (trace ++ oneTrace s) := by
  obtain ⟨runA, engineA, nextA, knownA⟩ := take_copy_observed phase.left phase.engA phase.slotsA pcA
  obtain ⟨runB, engineB, nextB, knownB⟩ := take_copy_observed phase.right phase.engB phase.slotsB pcB
  have data := copy_public (same.addresses phase.engA phase.engB (pcA.trans pcB.symm)) phase.engA.running phase.engB.running
  exact ⟨nextA, nextB, ⟨phase.left.append runA, phase.right.append (data.symm ▸ runB),
    engineA, engineB, knownA, knownB⟩⟩

theorem paired_compute {base : Val} {a b : Invocation base} (same : SamePublic a b)
    {s t : Cpu} {trace} (phase : PairedArithmetic a b s t (parsedSlots a) trace)
    (pcA : s.rip = base + 216#64) (pcB : t.rip = base + 216#64) (budget : trace.length ≤ 300) :
    let x := coordinateNumber (byteView a.cpu.mem) (inputAt a.cpu).base false
    let y := coordinateNumber (byteView a.cpu.mem) (inputAt a.cpu).base true
    ∃ events outA outB, LinkedReplay (family base) a.authority a.cpu events outA ∧ LinkedReplay (family base) b.authority b.cpu events outB ∧ Engine a outA ∧ Engine b outB ∧
      outA.rip = base + 434#64 ∧ outB.rip = base + 434#64 ∧
      (workAt a.cpu).Computed (byteView outA.mem) x y ∧ (workAt b.cpu).Computed (byteView outB.mem) x y ∧ events.length ≤ 1904 := by
  let x := coordinateNumber (byteView a.cpu.mem) (inputAt a.cpu).base false
  let y := coordinateNumber (byteView a.cpu.mem) (inputAt a.cpu).base true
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

  have arithmetic : 300 + 8 + ((callArguments 0).length + 1 + (fieldCode (operationAt 0)).length) + ((callArguments 1).length + 1 + (fieldCode (operationAt 1)).length) + ((callArguments 2).length + 1 + (fieldCode (operationAt 2)).length) + ((callArguments 3).length + 1 + (fieldCode (operationAt 3)).length) + ((callArguments 4).length + 1 + (fieldCode (operationAt 4)).length) + ((callArguments 5).length + 1 + (fieldCode (operationAt 5)).length) + ((callArguments 6).length + 1 + (fieldCode (operationAt 6)).length) + ((callArguments 7).length + 1 + (fieldCode (operationAt 7)).length) + ((callArguments 8).length + 1 + (fieldCode (operationAt 8)).length) ≤ 1904 :=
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

end Crypto.P256.PointLoad.X86_64
