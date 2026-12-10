import Proofs.BlsG1Uncompress.RISCVWire
import Proofs.BlsG1Uncompress.RISCVParserRejectReturn

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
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
    ∃ events left right, LinkedRun base (proofView base s) events left ∧
      LinkedRun base (proofView base t) events right ∧ SerialResult s left ∧ SerialResult t right := by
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
  have copyA : FiniteCopyAccess x := caller_finite_copy memA
  have copyB : FiniteCopyAccess y := caller_finite_copy memB
  have compressedA : (a.mem.read8 (a.reg 10#5)).zeroExtend 64 &&& 128#64 ≠ 0#64 := by
    rw [caller_header s] at compressed
    simpa only [a, Crypto.BlsFp6Mul.RISCV64.view_register, Crypto.BlsFp6Mul.RISCV64.view_mem,
      Crypto.BlsFp6Mul.RISCV64.restricted_read8] using (wire_compressed _).mpr compressed
  have finiteA : (a.mem.read8 (a.reg 10#5)).zeroExtend 64 &&& 64#64 = 0#64 := by
    rw [caller_header s] at finite
    simpa only [a, Crypto.BlsFp6Mul.RISCV64.view_register, Crypto.BlsFp6Mul.RISCV64.view_mem,
      Crypto.BlsFp6Mul.RISCV64.restricted_read8] using (wire_finite _).mpr finite
  obtain ⟨initial, prepared, frontA, frontB, parseA, parseB, flow⟩ :=
    finite_entry_prepare_paired a b pcS pcT (same.flow pcS pcT) (caller_header_eq (by simpa only [a, b, caller_bytes_view] using same.bytes))
      compressedA finiteA (caller_wrapper_loaded imgA) (caller_wrapper_loaded imgB)
      (caller_wrapper_grants imgA) (caller_wrapper_grants imgB) accessA accessB copyA copyB
  have ctxA : FiniteContext base s := ⟨memoryS, imageS, initial, frontA⟩
  have ctxB : FiniteContext base t := ⟨memoryT, imageT, initial, frontB⟩
  have stack := flow.regs 2#5 (by decide)
  have output := flow.regs 18#5 (by decide)
  have header := flow.regs 19#5 (by decide)
  have inputA : parserBytes base x = (callerBytes s).set 0 ((callerBytes s)[0] &&& 0x1f) := by
    have encoded := finite_entry_encoding base a accessA copyA
    change parserBytes base x = (callerBytes a).set 0 ((callerBytes a)[0] &&& 0x1f) at encoded
    simpa only [a, caller_bytes_view] using encoded
  have inputB : parserBytes base y = (callerBytes t).set 0 ((callerBytes t)[0] &&& 0x1f) := by
    have encoded := finite_entry_encoding base b accessB copyB
    change parserBytes base y = (callerBytes b).set 0 ((callerBytes b)[0] &&& 0x1f) at encoded
    simpa only [b, caller_bytes_view] using encoded
  have parseSame : parserBytes base x = parserBytes base y := by rw [inputA, inputB, same.bytes]
  have validA := parser_valid_iff copyA ctxA.parser parseA
  have validB := parser_valid_iff copyB ctxB.parser parseB
  have completeStackA (out : CPU) (h : out.reg 2#5 = x.reg 2#5 + 320#64) : out.reg 2#5 = s.reg 2#5 := by
    rw [h, (finite_entry_state a).1, BitVec.sub_add_cancel]
    rfl
  have completeStackB (out : CPU) (h : out.reg 2#5 = y.reg 2#5 + 320#64) : out.reg 2#5 = t.reg 2#5 := by
    rw [h, (finite_entry_state b).1, BitVec.sub_add_cancel]
    rfl
  have outA : x.reg 18#5 = s.reg 11#5 := (finite_entry_state a).2.2.1
  have outB : y.reg 18#5 = t.reg 11#5 := (finite_entry_state b).2.2.1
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
  have frontLeft : LinkedRun base a initial x := ExtendedReplay.ofLinked frontA.linked
  have frontRight : LinkedRun base b initial y := ExtendedReplay.ofLinked frontB.linked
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
      obtain ⟨seen, l, r, runA, runB, codeA, codeB, spA, spB, _, _, resultA, resultB⟩ :=
        finite_parser_sqrt_reject_return (parser_linked base) nested (multiply_linked base) cube (add_linked base)
          copyA copyB ctxA.parser ctxB.parser parseA parseB stack goodA goodB
          ctxA.wrapper.1 ctxB.wrapper.1 ctxA.wrapper.2 ctxB.wrapper.2
          ctxA.square ctxB.square ctxA.cube ctxB.cube ctxA.addition ctxB.addition (ctxA.sqrt ramS) (ctxB.sqrt ramT)
          decoded decoded decodedA decodedB root root (callerBytes s) (callerBytes t)
          compressed (same.bytes ▸ compressed) finite (same.bytes ▸ finite) inputA inputB ctxA.restore_grants ctxB.restore_grants
      exact ⟨initial ++ seen, l, r, frontLeft.append runA, frontRight.append runB,
        result_reject resultA codeA (completeStackA l spA), result_reject resultB codeB (completeStackB r spB)⟩
    | some value =>
      have inputAccepted := finite_input_success (callerBytes s) decoded value compressed finite
        ((congrArg Crypto.BlsFpFromBytes.reference inputA).symm.trans decodedA) root
      have acceptedA : (Crypto.BlsG1Uncompress.reference (callerBytes s)).isSome = true :=
        congrArg Option.isSome inputAccepted
      have acceptedB : (Crypto.BlsG1Uncompress.reference (callerBytes t)).isSome = true :=
        (congrArg (fun input => (Crypto.BlsG1Uncompress.reference input).isSome) same.bytes).symm.trans acceptedA
      obtain ⟨seen, l, r, runA, runB, codeA, codeB, spA, spB, resultA, resultB⟩ :=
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
      exact ⟨initial ++ seen, l, r, frontLeft.append runA, frontRight.append runB,
        result_accept resultA codeA (completeStackA l spA), result_accept resultB codeB (completeStackB r spB)⟩
  · have badA := fun h => good (validA.mp h)
    have badB := fun h => good (parseSame.symm ▸ validB.mp h)
    obtain ⟨seen, l, r, runA, runB, codeA, codeB, spA, spB⟩ :=
      finite_parser_reject_return_paired (parser_linked base) copyA copyB ctxA.parser ctxB.parser parseA parseB stack badA badB
        ctxA.wrapper.1 ctxB.wrapper.1 ctxA.wrapper.2 ctxB.wrapper.2 ctxA.restore_grants ctxB.restore_grants
    have rejected := Crypto.BlsFpFromBytes.reference_invalid (parserBytes base x) (Nat.le_of_not_gt good)
    have resultA : Crypto.BlsG1Uncompress.reference (callerBytes s) = none := by
      rw [finite_input_reference _ compressed finite, ← inputA, rejected]
      rfl
    have resultB := congrArg Crypto.BlsG1Uncompress.reference same.bytes.symm |>.trans resultA
    exact ⟨initial ++ seen, l, r, frontLeft.append (ExtendedReplay.ofLinked runA), frontRight.append (ExtendedReplay.ofLinked runB),
      result_reject resultA codeA (completeStackA l spA), result_reject resultB codeB (completeStackB r spB)⟩

end Crypto.BlsG1Uncompress.RISCV64
