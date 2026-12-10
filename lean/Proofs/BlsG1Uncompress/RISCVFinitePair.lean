import Proofs.BlsG1Uncompress.RISCVWire
import Proofs.BlsG1Uncompress.RISCVParserRejectReturn
import Proofs.BlsG1Uncompress.RISCVReplayView
import Proofs.BlsG1Uncompress.RISCVSerialABI

set_option maxRecDepth 20000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view view_register view_mem restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Uncompress.ARM64 (readWords_view readMemoryBytes read_word_bytes)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement modulus)
open EthLib.Base.ByteOrder (ofLE)

theorem ExtendedReplay.ofLinked {base : Addr} {pc sc : List (List (Array UInt8) × Addr)}
    {s t : CPU} {e : List (List Access)} (path : LinkedReplay base pc s e t) :
    ExtendedReplay base pc sc s e t := by
  simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly (scalarChildren := sc) path (.nil t)) (.nil t)

abbrev LinkedRun (base : Addr) :=
  ExtendedReplay base (linkedPolyChildren base) (linkedScalarChildren base)

structure SamePublic (s t : CPU) : Prop where
  stack : s.reg 2#5 = t.reg 2#5
  input : s.reg 10#5 = t.reg 10#5
  output : s.reg 11#5 = t.reg 11#5
  link : s.reg 1#5 = t.reg 1#5
  bytes : callerBytes s = callerBytes t

theorem SamePublic.flow {base : Addr} {s t : CPU} (same : SamePublic s t)
    (pcS : s.pc = base) (pcT : t.pc = base) :
    PublicFlow [0#5, 2#5, 10#5, 11#5] (proofView base s) (proofView base t) := by
  refine ⟨pcS.trans pcT.symm, ?_⟩
  intro r hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact same.stack
  · exact same.input
  · exact same.output

private theorem parser_valid_iff {base : Addr} {s : CPU} {e : List (List Access)}
    (access : FiniteCopyAccess s) (place : FiniteParserPlacement base s)
    (path : Replay base s e (finiteParserEntered base s)) :
    (parserChild (finite_parser_caller access place path)).valid ↔
      Crypto.BlsFpFromBytes.inputValue (parserBytes base s) < modulus := by
  have encode := finite_parser_encoding base s access
  change parserBytes base s = _ at encode
  unfold Crypto.BlsFpFromBytes.StandardRISCV64.Invocation.valid
  rw [parser_child_encoding base s access (finite_parser_caller access place path), encode]

structure SerialResult (s out : CPU) : Prop where
  status : out.reg 10#5 = Crypto.BlsG1Uncompress.status (callerBytes s)
  stack : out.reg 2#5 = s.reg 2#5
  coordinates : ∀ point, Crypto.BlsG1Uncompress.reference (callerBytes s) = some point →
    readPoint out.mem (s.reg 11#5) = point

theorem result_reject {s out : CPU} (bad : Crypto.BlsG1Uncompress.reference (callerBytes s) = none)
    (status : out.reg 10#5 = 10#64) (stack : out.reg 2#5 = s.reg 2#5) : SerialResult s out :=
  ⟨by simpa only [Crypto.BlsG1Uncompress.status, bad, Option.isSome_none, Bool.false_eq_true, if_false] using status,
    stack, fun _ h => by
      have impossible := bad.symm.trans h
      cases impossible⟩

theorem result_accept {s out : CPU}
    (point : Crypto.BlsG1Uncompress.reference (callerBytes s) = some (readPoint out.mem (s.reg 11#5)))
    (status : out.reg 10#5 = 0#64) (stack : out.reg 2#5 = s.reg 2#5) : SerialResult s out :=
  ⟨by simpa only [Crypto.BlsG1Uncompress.status, point, Option.isSome_some, if_true] using status,
    stack, fun _ h => Option.some.inj (point.symm.trans h)⟩

theorem finite_stage_encoding {base : Addr} {s : CPU} (h : FiniteContext base s) :
    parserBytes base (finiteView base s) = (callerBytes s).set 0 ((callerBytes s)[0] &&& 0x1f) := by
  let a := proofView base s
  let x := finiteView base s
  have initial := caller_entry_access (caller_memory_view base h.memory)
  change (readWords (finiteParserEntered base x).mem ((finiteParserEntered base x).reg 10#5)).bytes = _
  rw [finite_parser_encoding base x h.copy_input, view_mem, readWords_view, view_register]
  rw [read_word_bytes, (finite_entry_state a).2.1, (finite_entry_state a).2.2.2.2, saved_input_bytes a initial]
  change (callerBytes a).set 0 ((callerBytes a)[0] &&& 0x1f) = _
  rw [caller_bytes_view]

theorem SerialResult.restore_view {s proofOut actual : CPU} {sc : Crypto.Baseline.BorrowScope}
    (res : SerialResult s proofOut) (seen : proofOut = view sc actual) :
    SerialResult s actual := by
  refine ⟨?_, ?_, ?_⟩
  · have h := res.status
    rwa [seen, view_register] at h
  · have h := res.stack
    rwa [seen, view_register] at h
  · intro point h
    have coords := res.coordinates point h
    simpa only [seen, readPoint, view_mem, readWords_view] using coords

attribute [local irreducible] finiteEntry Crypto.BlsFp2Sgn0.RISCV64.execute
theorem finite_stage_restore {base : Addr} {s out : CPU} {initial events : List (List Access)}
    (memory : CallerMemory s) (front : Replay base (proofView base s) initial (finiteReady base s))
    (path : LinkedRun base (finiteView base s) events out) (result : SerialResult s out)
    (slots : RestoredSlots ((finiteView base s).reg 2#5) out) :
    ∃ restored, LinkedRun base (proofView base s) (initial ++ events) restored ∧
      SerialResult s restored ∧ SerialABI s restored := by
  obtain ⟨restored, tail, seen, frame⟩ := path.restore (finiteScope base s) (finiteReady base s) rfl
  let a := proofView base s
  have snapshot (p : Addr) (saved : (captureSavedRegion a).Contains p) :
      restored.mem.cells p = (Crypto.BlsFp2Sgn0.RISCV64.execute capture a).mem.cells p := by
    have safe : ¬(finiteScope base s).exclusive p := by
      rintro (⟨_, outside⟩ | output)
      · exact outside saved
      · exact memory.stackOutput p ⟨saved_in_caller_stack memory _ saved, output⟩
    exact (frame p safe).trans (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p)
      (finite_entry_state a).2.2.2.2)
  have slotSP : (finiteView base s).reg 2#5 = a.reg 2#5 - 320#64 :=
    (view_register _ _ _).trans (finite_entry_state a).1
  have loads := slots.restore_view seen
  rw [slotSP] at loads
  have abi := serial_abi_of_slots (caller_memory_view base memory) loads snapshot
  exact ⟨restored, (ExtendedReplay.ofLinked front.linked).append tail, result.restore_view seen, abi.view_origin⟩


def instructionBound : Nat := Crypto.BlsFpSqrt.RISCV64.Standard.instructionBound + 33000

theorem finite_paired {base : Addr} {s t : CPU} (pcS : s.pc = base) (pcT : t.pc = base)
    (same : SamePublic s t)
    (memoryS : CallerMemory s) (memoryT : CallerMemory t)
    (imageS : CallerImage base s) (imageT : CallerImage base t)
    (ramS : ∀ p, (scope base s).protected p → RAMWindow p 1)
    (ramT : ∀ p, (scope base t).protected p → RAMWindow p 1)
    (compressed : (callerBytes s)[0] &&& 0x80 ≠ 0)
    (finite : (callerBytes s)[0] &&& 0x40 = 0)
    (writableS : (Crypto.BlsG1Uncompress.reference (callerBytes s)).isSome = true → OutputWritable s)
    (writableT : (Crypto.BlsG1Uncompress.reference (callerBytes t)).isSome = true → OutputWritable t) :
    ∃ events left right, events.length ≤ instructionBound ∧ LinkedRun base (proofView base s) events left ∧
      LinkedRun base (proofView base t) events right ∧ SerialResult s left ∧ SerialResult t right ∧
      SerialABI s left ∧ SerialABI t right := by
  let a := proofView base s
  let b := proofView base t
  let x := finiteView base s
  let y := finiteView base t
  have memA := caller_memory_view base memoryS
  have memB := caller_memory_view base memoryT
  have imgA := caller_image_view imageS
  have imgB := caller_image_view imageT
  have accessA := caller_entry_access memA
  have accessB := caller_entry_access memB
  have compressedA : (a.mem.read8 (a.reg 10#5)).zeroExtend 64 &&& 128#64 ≠ 0#64 := by
    rw [caller_header s] at compressed
    simpa only [a, Crypto.BlsFp6Mul.RISCV64.view_register, Crypto.BlsFp6Mul.RISCV64.view_mem,
      Crypto.BlsFp6Mul.RISCV64.restricted_read8] using (wire_compressed _).mpr compressed
  have finiteA : (a.mem.read8 (a.reg 10#5)).zeroExtend 64 &&& 64#64 = 0#64 := by
    rw [caller_header s] at finite
    simpa only [a, Crypto.BlsFp6Mul.RISCV64.view_register, Crypto.BlsFp6Mul.RISCV64.view_mem,
      Crypto.BlsFp6Mul.RISCV64.restricted_read8] using (wire_finite _).mpr finite
  obtain ⟨initial, initialLen, frontA, frontB, locA, locB, flow⟩ :=
    finite_entry_dispatch_paired a b pcS pcT (same.flow pcS pcT) (caller_header_eq (by simpa only [a, b, caller_bytes_view] using same.bytes))
      compressedA finiteA (caller_wrapper_loaded imgA) (caller_wrapper_loaded imgB)
      (caller_wrapper_grants imgA) (caller_wrapper_grants imgB) accessA accessB
  have ctxA : FiniteContext base s := ⟨memoryS, imageS, initial, frontA⟩
  have ctxB : FiniteContext base t := ⟨memoryT, imageT, initial, frontB⟩
  have stagedFlow : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] x y := by
    constructor
    · exact flow.pc
    · intro r hit
      simpa only [x, y, view_register] using flow.regs r hit
  have copyA := ctxA.copy_input
  have copyB := ctxB.copy_input
  obtain ⟨parseEvents, parseLen, parseA, parseB⟩ := finite_parser_paired x y locA locB ctxA.wrapper.1 ctxB.wrapper.1
    ctxA.wrapper.2 ctxB.wrapper.2 stagedFlow copyA copyB
  have stack := stagedFlow.regs 2#5 (by decide)
  have output := stagedFlow.regs 18#5 (by decide)
  have header := stagedFlow.regs 19#5 (by decide)
  have inputA := finite_stage_encoding ctxA
  have inputB := finite_stage_encoding ctxB
  have parseSame : parserBytes base x = parserBytes base y := by rw [inputA, inputB, same.bytes]
  have validA := parser_valid_iff copyA ctxA.parser parseA
  have validB := parser_valid_iff copyB ctxB.parser parseB
  have completeStackA (out : CPU) (h : out.reg 2#5 = x.reg 2#5 + 320#64) : out.reg 2#5 = s.reg 2#5 := by
    rw [h, show x.reg 2#5 = (finiteReady base s).reg 2#5 from view_register _ _ _, (finite_entry_state a).1, BitVec.sub_add_cancel]
    rfl
  have completeStackB (out : CPU) (h : out.reg 2#5 = y.reg 2#5 + 320#64) : out.reg 2#5 = t.reg 2#5 := by
    rw [h, show y.reg 2#5 = (finiteReady base t).reg 2#5 from view_register _ _ _, (finite_entry_state b).1, BitVec.sub_add_cancel]
    rfl
  have outA : x.reg 18#5 = s.reg 11#5 := (view_register _ _ _).trans (finite_entry_state a).2.2.1
  have outB : y.reg 18#5 = t.reg 11#5 := (view_register _ _ _).trans (finite_entry_state b).2.2.1
  have nested : (Crypto.BlsFpMul.Standard.riscvInstructions,
    Crypto.BlsFpFromBytes.StandardRISCV64.multiplyBase (parserTarget base)) ∈ linkedPolyChildren base := by
    rw [parser_multiply_target]
    exact multiply_linked base
  have cube : (Crypto.BlsFpMul.Standard.riscvInstructions, cubeStandardTarget base) ∈ linkedPolyChildren base :=
    multiply_linked base
  have canonical : (Crypto.BlsFpMul.Standard.riscvInstructions,
    Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplyBase (canonicalTarget base)) ∈ linkedPolyChildren base := by
    rw [canonical_multiply_target]
    exact multiply_linked base
  by_cases good : Crypto.BlsFpFromBytes.inputValue (parserBytes base x) < modulus
  · have goodA := validA.mpr good
    have goodB := validB.mpr (parseSame ▸ good)
    let decoded := EthLib.Base.ByteOrder.toLE 48 (Crypto.BlsFpMul.referenceValue
      (Crypto.BlsFpFromBytes.inputValue (parserBytes base x)) Crypto.BlsFpFromBytes.radixSquared)
    have decodedA : Crypto.BlsFpFromBytes.reference (parserBytes base x) = some decoded :=
      Crypto.BlsFpFromBytes.reference_valid _ good
    have decodedB : Crypto.BlsFpFromBytes.reference (parserBytes base y) = some decoded :=
      (congrArg Crypto.BlsFpFromBytes.reference parseSame).symm.trans decodedA
    cases root : Crypto.BlsFpSqrt.reference (ofLE (rhs decoded)) with
    | none =>
      obtain ⟨seen, l, r, seenLen, runA, runB, codeA, codeB, spA, spB, _, _, resultA, resultB, slotsA, slotsB⟩ :=
        finite_parser_sqrt_reject_return (parser_linked base) nested (multiply_linked base) cube (add_linked base)
          copyA copyB ctxA.parser ctxB.parser parseA parseB stack goodA goodB
          ctxA.wrapper.1 ctxB.wrapper.1 ctxA.wrapper.2 ctxB.wrapper.2
          ctxA.square ctxB.square ctxA.cube ctxB.cube ctxA.addition ctxB.addition (ctxA.sqrt ramS) (ctxB.sqrt ramT)
          decoded decoded decodedA decodedB root root (callerBytes s) (callerBytes t)
          compressed (same.bytes ▸ compressed) finite (same.bytes ▸ finite) inputA inputB ctxA.restore_grants ctxB.restore_grants
      obtain ⟨ll, pathA, ra, abiA⟩ := finite_stage_restore memoryS frontA runA (result_reject resultA codeA (completeStackA l spA)) slotsA
      obtain ⟨rr, pathB, rb, abiB⟩ := finite_stage_restore memoryT frontB runB (result_reject resultB codeB (completeStackB r spB)) slotsB
      exact ⟨initial ++ seen, ll, rr, by unfold instructionBound; simp only [List.length_append]; omega, pathA, pathB, ra, rb, abiA, abiB⟩
    | some value =>
      have inputAccepted := finite_input_success (callerBytes s) decoded value compressed finite
        ((congrArg Crypto.BlsFpFromBytes.reference inputA).symm.trans decodedA) root
      have acceptedA : (Crypto.BlsG1Uncompress.reference (callerBytes s)).isSome = true :=
        congrArg Option.isSome inputAccepted
      have acceptedB : (Crypto.BlsG1Uncompress.reference (callerBytes t)).isSome = true :=
        (congrArg (fun input => (Crypto.BlsG1Uncompress.reference input).isSome) same.bytes).symm.trans acceptedA
      obtain ⟨seen, l, r, seenLen, runA, runB, codeA, codeB, spA, spB, resultA, resultB, slotsA, slotsB⟩ :=
        finite_parser_linked_success (parser_linked base) nested (multiply_linked base) cube (add_linked base)
          copyA copyB ctxA.parser ctxB.parser parseA parseB stack goodA goodB
          ctxA.wrapper.1 ctxB.wrapper.1 ctxA.wrapper.2 ctxB.wrapper.2
          ctxA.square ctxB.square ctxA.cube ctxB.cube ctxA.addition ctxB.addition (ctxA.sqrt ramS) (ctxB.sqrt ramT)
          decoded decoded decodedA decodedB ctxA.sign ctxB.sign (sign_linked base) (canonical_linked base) canonical
          value value root root rfl output header ctxA.sign_grant ctxB.sign_grant ctxA.negate ctxB.negate
          (ctxA.tail_access (writableS acceptedA)) (ctxB.tail_access (writableT acceptedB)) (ctxA.literal_readonly .one) (ctxB.literal_readonly .one)
          (ctxA.words .one (by change 48 ≤ 48; decide)) (ctxB.words .one (by change 48 ≤ 48; decide))
          (callerBytes s) (callerBytes t) ⟨compressed, finite⟩ ⟨same.bytes ▸ compressed, same.bytes ▸ finite⟩
          inputA inputB (finite_wire memoryS) (finite_wire memoryT) (neg_linked base)
      rw [outA] at resultA
      rw [outB] at resultB
      obtain ⟨ll, pathA, ra, abiA⟩ := finite_stage_restore memoryS frontA runA (result_accept resultA codeA (completeStackA l spA)) slotsA
      obtain ⟨rr, pathB, rb, abiB⟩ := finite_stage_restore memoryT frontB runB (result_accept resultB codeB (completeStackB r spB)) slotsB
      exact ⟨initial ++ seen, ll, rr, by unfold instructionBound; simp only [List.length_append]; omega, pathA, pathB, ra, rb, abiA, abiB⟩
  · have badA := fun h => good (validA.mp h)
    have badB := fun h => good (parseSame.symm ▸ validB.mp h)
    obtain ⟨seen, l, r, seenLen, runA, runB, codeA, codeB, spA, spB, slotsA, slotsB⟩ :=
      finite_parser_reject_return_paired (parser_linked base) copyA copyB ctxA.parser ctxB.parser parseA parseB stack badA badB
        ctxA.wrapper.1 ctxB.wrapper.1 ctxA.wrapper.2 ctxB.wrapper.2 ctxA.restore_grants ctxB.restore_grants
    have rejected := Crypto.BlsFpFromBytes.reference_invalid (parserBytes base x) (Nat.le_of_not_gt good)
    have resultA : Crypto.BlsG1Uncompress.reference (callerBytes s) = none := by
      rw [finite_input_reference _ compressed finite, ← inputA, rejected]
      rfl
    have resultB := congrArg Crypto.BlsG1Uncompress.reference same.bytes.symm |>.trans resultA
    obtain ⟨ll, pathA, ra, abiA⟩ := finite_stage_restore memoryS frontA (ExtendedReplay.ofLinked runA)
      (result_reject resultA codeA (completeStackA l spA)) slotsA
    obtain ⟨rr, pathB, rb, abiB⟩ := finite_stage_restore memoryT frontB (ExtendedReplay.ofLinked runB)
      (result_reject resultB codeB (completeStackB r spB)) slotsB
    exact ⟨initial ++ seen, ll, rr, by unfold instructionBound; simp only [List.length_append]; omega, pathA, pathB, ra, rb, abiA, abiB⟩

end Crypto.BlsG1Uncompress.RISCV64
