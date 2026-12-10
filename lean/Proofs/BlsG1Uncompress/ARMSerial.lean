import Proofs.BlsG1Uncompress.ARMFiniteSuccess
import Proofs.BlsG1Uncompress.ARMInfinityResult
import Proofs.BlsG1Uncompress.ARMParseReject
import Proofs.BlsG1Uncompress.ARMRootReject
import Proofs.BlsG1Uncompress.ReferenceAgreement

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Neg (Point)
open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open EthLib.Base (packBytes)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (tailAllZero)

private theorem bits_of_byte (byte : BitVec 8) :
    ((UInt8.ofBitVec byte &&& 0x80 = 0) ↔ byte.getLsbD 7 = false) ∧
    ((UInt8.ofBitVec byte &&& 0x40 = 0) ↔ byte.getLsbD 6 = false) ∧
    decide (UInt8.ofBitVec byte &&& 0x20 ≠ 0) = byte.getLsbD 5 := by
  have certificate : ∀ n : Fin 256,
      let b := BitVec.ofNat 8 n.val
      ((UInt8.ofBitVec b &&& 0x80 = 0) ↔ b.getLsbD 7 = false) ∧
      ((UInt8.ofBitVec b &&& 0x40 = 0) ↔ b.getLsbD 6 = false) ∧
      decide (UInt8.ofBitVec b &&& 0x20 ≠ 0) = b.getLsbD 5 := by decide +kernel
  simpa only [BitVec.ofNat_toNat] using certificate ⟨byte.toNat, byte.isLt⟩

theorem wire_bits (s : State) :
    (((inputBytes s)[0] &&& 0x80 = 0) ↔ (wireHeader s).getLsbD 7 = false) ∧
    (((inputBytes s)[0] &&& 0x40 = 0) ↔ (wireHeader s).getLsbD 6 = false) ∧
    decide ((inputBytes s)[0] &&& 0x20 ≠ 0) = (wireHeader s).getLsbD 5 := by
  have byte : (inputBytes s)[0] = UInt8.ofBitVec (wireHeader s) := header_byte _ _
  rw [byte]
  exact bits_of_byte _

theorem wire_infinity (s : State) :
    validInfinity s ↔ (inputBytes s)[0] = 0xc0 ∧ tailAllZero (packBytes (inputBytes s)) 1 = true := by
  unfold validInfinity
  have byte : (inputBytes s)[0] = UInt8.ofBitVec (wireHeader s) := header_byte _ _
  have tail := tail_value_eq s.mem (input s).base
  rw [byte, ← UInt8.toBitVec_inj]
  change _ ↔ wireHeader s = 0xc0#8 ∧ _
  have bytes : inputBytes s = readMemoryBytes s.mem (input s).base := read_word_bytes _ _
  rw [bytes]
  exact and_congr_right' tail

def pointBytes (origin out : State) : Point :=
  let p := (output origin).base
  ⟨(readWords out.mem p).bytes, (readWords out.mem (p + 48#64)).bytes, (readWords out.mem (p + 96#64)).bytes⟩

structure SerialResult {base : Address} (c : Invocation base) (out : State) : Prop where
  status : out.readReg64 .x0 = status (inputBytes c.cpu)
  returned : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  live : out.status = .Running
  resultPoint : ∀ p, reference (inputBytes c.cpu) = some p → pointBytes c.cpu out = p
  rejected : reference (inputBytes c.cpu) = none →
    ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

theorem serial_rejected {base : Address} {c : Invocation base} {out : State}
    (facts : RejectedHeader c out) (refusal : reference (inputBytes c.cpu) = none) :
    SerialResult c out := by
  refine ⟨?_, facts.returns, facts.stack, facts.regs, facts.running, ?_, ?_, ?_⟩
  · rw [status, refusal]
    exact facts.status
  · intro p result
    rw [refusal] at result
    cases result
  · intro _ p held
    exact facts.frame p (fun hit => c.stackOutput p ⟨hit, held⟩)
  · intro p outside _
    exact facts.frame p outside

theorem serial_accepted {base : Address} {c : Invocation base} {out : State}
    (success : out.readReg64 .x0 = 0#64) (code : out.pc = c.cpu.readReg64 .lr) (sp : out.sp = c.cpu.sp)
    (saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val))
    (live : out.status = .Running)
    (frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p)
    (correct : reference (inputBytes c.cpu) = some (pointBytes c.cpu out)) : SerialResult c out := by
  refine ⟨?_, code, sp, saved, live, ?_, ?_, frame⟩
  · rw [status, correct]
    exact success
  · intro p expected
    rw [correct] at expected
    exact Option.some.inj expected
  · intro failure
    rw [correct] at failure
    cases failure


private abbrev Completes {base : Address} (c : Invocation base) :=
  ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ SerialResult c out

set_option maxRecDepth 12000 in
private theorem infinity_case {base : Address} (c : Invocation base)
    (compressedFlag : (wireHeader c.cpu).getLsbD 7 = true)
    (infinityFlag : (wireHeader c.cpu).getLsbD 6 = true)
    (compressed : (inputBytes c.cpu)[0] &&& 0x80 ≠ 0)
    (infinity : (inputBytes c.cpu)[0] &&& 0x40 ≠ 0) : Completes c := by
  have model := (schedule_eq_reference (inputBytes c.cpu)).symm.trans (schedule_infinity _ compressed infinity)
  by_cases valid : validInfinity c.cpu
  · obtain ⟨out, _, path, accepted⟩ := accept_infinity c compressedFlag infinityFlag valid
    have ref := model.trans (if_pos ((wire_infinity c.cpu).mp valid))
    have point : pointBytes c.cpu out =
        ⟨toLE 48 (2 ^ 384 % modulus), toLE 48 (2 ^ 384 % modulus), toLE 48 0⟩ := by
      simp only [pointBytes, accepted.xBytes, accepted.yBytes, accepted.zBytes]
    rw [← point] at ref
    exact ⟨out, _, path, serial_accepted accepted.value accepted.pc accepted.stack accepted.saved
      accepted.live accepted.frame ref⟩
  · obtain ⟨out, _, path, rejected⟩ := reject_infinity c compressedFlag infinityFlag valid
    have ref := model.trans (if_neg (fun h => valid ((wire_infinity c.cpu).mpr h)))
    exact ⟨out, _, path, serial_rejected rejected ref⟩

theorem finite_reference (s : State) (compressed : (inputBytes s)[0] &&& 0x80 ≠ 0)
    (finite : (inputBytes s)[0] &&& 0x40 = 0) :
    reference (inputBytes s) =
      (BlsFpFromBytes.reference (clearedEncoding s)).bind (fun x =>
        (rootReference x).map (fun r => ⟨x, selectedY s r, toLE 48 (2 ^ 384 % modulus)⟩)) := by
  have sign := (wire_bits s).2.2
  have model := (schedule_eq_reference (inputBytes s)).symm.trans (schedule_finite _ compressed finite)
  simpa only [clearedEncoding, rootReference, selectedY, sign] using model

set_option maxRecDepth 12000 in
private theorem root_case {base : Address} (c : Invocation base)
    (compressed : (wireHeader c.cpu).getLsbD 7 = true)
    (finite : (wireHeader c.cpu).getLsbD 6 = false)
    {x : FieldElement} (parsed : BlsFpFromBytes.reference (clearedEncoding c.cpu) = some x)
    (matching : reference (inputBytes c.cpu) =
        (rootReference x).map (fun r => ⟨x, selectedY c.cpu r, toLE 48 (2 ^ 384 % modulus)⟩)) : Completes c := by
  cases root : rootReference x with
  | none =>
    obtain ⟨out, _, path, rejected⟩ := reject_root c compressed finite parsed root
    have failed : reference (inputBytes c.cpu) = none := by
      simpa only [root, Option.map_none] using matching
    exact ⟨out, _, path, serial_rejected rejected failed⟩
  | some r =>
    obtain ⟨out, _, path, accepted⟩ := accept_finite c compressed finite parsed root
    have point : pointBytes c.cpu out = ⟨x, selectedY c.cpu r, toLE 48 (2 ^ 384 % modulus)⟩ := by
      simp only [pointBytes, accepted.xBytes, accepted.yBytes, accepted.zBytes]
    have stored : reference (inputBytes c.cpu) = some (pointBytes c.cpu out) := by
      simpa only [root, Option.map_some, point] using matching
    exact ⟨out, _, path, serial_accepted accepted.value accepted.pc accepted.stack accepted.saved
      accepted.live accepted.frame stored⟩

private theorem absent_case {base : Address} (c : Invocation base)
    (uncompressed : (wireHeader c.cpu).getLsbD 7 = false) : Completes c := by
  obtain ⟨out, _, path, rejected⟩ := reject_header c uncompressed
  have absent := (wire_bits c.cpu).1.mpr uncompressed
  have ref := (schedule_eq_reference (inputBytes c.cpu)).symm.trans (schedule_uncompressed _ absent)
  exact ⟨out, _, path, serial_rejected rejected ref⟩

attribute [local irreducible] BlsFpFromBytes.reference rootReference reference clearedEncoding

private theorem option_cases {α β : Type} {Q : Prop}
    (value : Option α) (result : Option β) (decode : α → Option β)
    (matching : result = value.bind decode)
    (unavailable : value = none → result = none → Q)
    (available : ∀ x, value = some x → result = decode x → Q) : Q :=
  match value, matching, unavailable, available with
  | none, matching, unavailable, _ => unavailable rfl matching
  | some x, matching, _, available => available x rfl matching

private theorem parse_rejected_case {base : Address} (c : Invocation base)
    (compressed : (wireHeader c.cpu).getLsbD 7 = true) (finite : (wireHeader c.cpu).getLsbD 6 = false)
    (parsed : BlsFpFromBytes.reference (clearedEncoding c.cpu) = none)
    (matching : reference (inputBytes c.cpu) = none) : Completes c := by
  obtain ⟨out, events, path, rejected⟩ := reject_parse c compressed finite parsed
  exact ⟨out, events, path, serial_rejected rejected matching⟩

private def decodeRoot (s : State) (x : FieldElement) : Option Point :=
  (rootReference x).map (fun r => ⟨x, selectedY s r, toLE 48 (2 ^ 384 % modulus)⟩)

private theorem parsed_case {base : Address} (c : Invocation base)
    (compressed : (wireHeader c.cpu).getLsbD 7 = true) (finite : (wireHeader c.cpu).getLsbD 6 = false)
    (value : Option FieldElement) (parsed : BlsFpFromBytes.reference (clearedEncoding c.cpu) = value)
    (matching : reference (inputBytes c.cpu) = value.bind (decodeRoot c.cpu)) :
    Completes c :=
  option_cases value (reference (inputBytes c.cpu)) (decodeRoot c.cpu) matching
    (fun empty rejected => parse_rejected_case c compressed finite (parsed.trans empty) rejected)
    (fun x someX accepted => root_case c compressed finite (x := x) (parsed.trans someX) accepted)

private theorem finite_case {base : Address} (c : Invocation base)
    (compressed : (wireHeader c.cpu).getLsbD 7 = true) (finite : (wireHeader c.cpu).getLsbD 6 = false)
    (present : (inputBytes c.cpu)[0] &&& 0x80 ≠ 0) (nonInfinity : (inputBytes c.cpu)[0] &&& 0x40 = 0) :
    Completes c :=
  parsed_case c compressed finite _ rfl (finite_reference c.cpu present nonInfinity)

theorem serial {base : Address} (c : Invocation base) : Completes c := by
  have ⟨compressionFlag, infinityFlag, _⟩ := wire_bits c.cpu
  by_cases compressed : (wireHeader c.cpu).getLsbD 7 = true
  · have present : (inputBytes c.cpu)[0] &&& 0x80 ≠ 0 := fun h =>
      Bool.noConfusion (compressed.symm.trans (compressionFlag.mp h))
    by_cases infinity : (wireHeader c.cpu).getLsbD 6 = true
    · have nonfinite : (inputBytes c.cpu)[0] &&& 0x40 ≠ 0 := fun h =>
        Bool.noConfusion (infinity.symm.trans (infinityFlag.mp h))
      exact infinity_case c compressed infinity present nonfinite
    · have finite := Bool.eq_false_of_not_eq_true infinity
      exact finite_case c compressed finite present (infinityFlag.mpr finite)
  · exact absent_case c (Bool.eq_false_of_not_eq_true compressed)

end Crypto.BlsG1Uncompress.ARM64
