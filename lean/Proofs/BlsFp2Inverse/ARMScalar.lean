import Proofs.BlsFp2Inverse.ARMInvocation
import Proofs.BlsFp2Inverse.ARMStable
import Proofs.BlsFp2SquareStandard.ARMLeaf

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted)
open Crypto.BlsFpNeg (Words modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (fieldRegion fieldValue FieldWrite)

structure ScalarResult (s out : State) (backing : Arm64.Memory) (destination : Address) (value : Nat) where
  words : Words
  stored : FieldWrite backing out.mem destination words
  numeric : words.value = value
  pc : out.pc = s.readReg64 .lr
  sp : out.sp = s.sp
  live : out.status = s.status
  output : out.readReg64 .x19 = s.readReg64 .x19
  input : out.readReg64 .x20 = s.readReg64 .x20
  kept : Kept s out

theorem ScalarResult.realized_value {s out : State} {backing : Arm64.Memory} {destination : Address} {value : Nat}
    (h : ScalarResult s out backing destination value) : fieldValue out.mem destination = value :=
  (congrArg Words.value h.stored.result).trans h.numeric

open Crypto.BlsFpAdd.ARM64.Standard in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem add_run {base : Address} {s : State} (pc : s.pc = operationAt .add base)
    (loaded : (imageAt base .add).CodeLoaded s.mem) (live : s.status = .Running)
    (ops : Operands (runDecoded entryMoves s))
    (left : fieldValue s.mem (s.readReg64 .x0) < modulus)
    (right : fieldValue s.mem (s.readReg64 .x1) < modulus)
    (valid : (Crypto.BlsFp2Mul.fieldRegion (s.readReg64 .x2)).Valid) :
    let out := runDecoded fullCode s
    ∃ events, Replay (imageAt base .add) s fullCode events out ∧
      LinkedExecution (imageAt base) s events out ∧
      Nonempty (ScalarResult s out s.mem (s.readReg64 .x2)
        ((fieldValue s.mem (s.readReg64 .x0) + fieldValue s.mem (s.readReg64 .x1)) % modulus)) := by
  obtain ⟨⟨word, _, stored, numeric, link, stack, running, _, ptr, src⟩⟩ :=
    Crypto.BlsFp2SquareStandard.ARM64.add_native s ops left right valid
  have checked : Crypto.Poly1305.ARM64.checkStraightLine Crypto.BlsFpAdd.ARM64.Standard.program 0 fullCode = true := by decide +kernel
  have pc' : s.pc = operationAt .add base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨events, walk⟩ := Crypto.Poly1305.ARM64.fragment_replay checked pc' loaded (running.trans live)
  have kept : Kept s (runDecoded fullCode s) := by
    apply Crypto.AES128CTR.ARM64.decoded_register_frame
    decide +kernel
  exact ⟨events, walk, replay_linked (routine := Image.add) walk (checkStraightLine_permitted checked),
    ⟨⟨word, stored, numeric, link, stack, running, ptr, src, kept⟩⟩⟩

open Crypto.BlsFpMul.ARM64 in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem mul_run {base : Address} {s : State} (pc : s.pc = operationAt .multiply base)
    (loaded : (imageAt base .multiply).CodeLoaded s.mem) (live : s.status = .Running)
    (ops : StagedOperands s) (valid : (Crypto.BlsFp2Mul.fieldRegion (s.readReg64 .x2)).Valid) :
    let out := runDecoded stagedCode s
    ∃ events, Replay (imageAt base .multiply) s stagedCode events out ∧
      LinkedExecution (imageAt base) s events out ∧
      Nonempty (ScalarResult s out (frameMemory s) (s.readReg64 .x2)
        (Crypto.BlsFpMul.referenceValue (fieldValue s.mem (s.readReg64 .x0))
          (fieldValue s.mem (s.readReg64 .x1)))) := by
  obtain ⟨⟨word, _, stored, numeric, link, stack, running, _, ptr, src⟩⟩ :=
    Crypto.BlsFp2SquareStandard.ARM64.mul_native s ops valid
  have pc' : s.pc = operationAt .multiply base + BitVec.ofNat 64 0 := by simpa using pc
  have checked := Crypto.BlsFp2SquareStandard.ARM64.checked_leaf .multiply
  obtain ⟨events, walk⟩ := Crypto.Poly1305.ARM64.fragment_replay checked pc' loaded (running.trans live)
  obtain ⟨_, _, _, _, _, _, _, _, _, saved21, saved22⟩ := staged_serial s ops
  let keep := fun n => keptRegister n && n != 21 && n != 22
  have untouched := Crypto.AES128CTR.ARM64.decoded_register_frame keep stagedCode s (by decide +kernel)
  have kept : Kept s (runDecoded stagedCode s) := by
    refine ⟨?_, untouched.vectors, untouched.fpsr, untouched.threadPointer⟩
    intro r holds
    by_cases eq21 : r = 21#5
    · subst r; exact saved21
    by_cases eq22 : r = 22#5
    · subst r; exact saved22
    exact untouched.regs r (by
      have ne21 : r.toNat ≠ 21 := fun h => eq21 (BitVec.eq_of_toNat_eq h)
      have ne22 : r.toNat ≠ 22 := fun h => eq22 (BitVec.eq_of_toNat_eq h)
      simp [keep, holds, ne21, ne22])
  exact ⟨events, walk, replay_linked (routine := Image.multiply) walk (checkStraightLine_permitted checked),
    ⟨⟨word, stored, numeric, link, stack, running, ptr, src, kept⟩⟩⟩

open Crypto.BlsFpNeg.ARM64.Standard (entryMoves) in
open Crypto.BlsFpNeg.ARM64.Standard.Actual (Operands fullCode entry_serial native_trace image_decodes frame) in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem neg_run {base : Address} {s : State} (pc : s.pc = operationAt .negate base)
    (loaded : (imageAt base .negate).CodeLoaded s.mem) (live : s.status = .Running)
    (ops : Operands (runDecoded entryMoves s)) (valid : (Crypto.BlsFp2Mul.fieldRegion (s.readReg64 .x1)).Valid)
    (input : fieldValue s.mem (s.readReg64 .x0) < modulus) :
    let out := runDecoded fullCode s
    ∃ events, Replay (imageAt base .negate) s fullCode events out ∧
      LinkedExecution (imageAt base) s events out ∧
      Nonempty (ScalarResult s out s.mem (s.readReg64 .x1) ((modulus - fieldValue s.mem (s.readReg64 .x0)) % modulus)) := by
  obtain ⟨memory, link, stack, running, _, _⟩ := entry_serial s ops input
  obtain ⟨events, walk⟩ := native_trace pc live loaded ops input
  have regs := Crypto.BlsFpNeg.ARM64.Standard.Actual.frame s
  have values := Crypto.BlsFpNeg.negateWords_reference (readWords s.mem (s.readReg64 .x0)) input
  unfold Crypto.BlsFpNeg.Result Crypto.BlsFpNeg.reference at values
  rw [ofLE_words, ofLE_words] at values
  have kept : Kept s (runDecoded fullCode s) := by
    apply Crypto.AES128CTR.ARM64.decoded_register_frame
    decide +kernel
  refine ⟨events, walk, replay_linked (routine := Image.negate) walk (checkStraightLine_permitted image_decodes),
    ⟨⟨_, ?_, values, link, stack, running, regs.regs 19#5 (by decide), regs.regs 20#5 (by decide), kept⟩⟩⟩
  rw [memory]
  exact FieldWrite.of_store _ _ _ valid

end Crypto.BlsFp2Inverse.ARM64
