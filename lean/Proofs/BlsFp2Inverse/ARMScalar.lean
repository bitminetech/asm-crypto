import Proofs.BlsFp2Inverse.ARMInvocation
import Proofs.BlsFp2Inverse.ARMStable
import Proofs.BlsFp2Square.ARMLeaf

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted)
open Crypto.BlsFpNeg (Words modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFp2Mul (fieldRegion fieldValue FieldWrite)

structure ScalarResult (s out : State) (backing : Arm64.Memory) (value : Nat) where
  words : Words
  stored : FieldWrite backing out.mem (s.readReg64 .x0) words
  numeric : words.value = value
  pc : out.pc = s.readReg64 .lr
  sp : out.sp = s.sp
  live : out.status = s.status
  output : out.readReg64 .x19 = s.readReg64 .x19
  input : out.readReg64 .x20 = s.readReg64 .x20
  kept : Kept s out

theorem ScalarResult.realized_value {s out : State} {backing : Arm64.Memory} {value : Nat}
    (h : ScalarResult s out backing value) : fieldValue out.mem (s.readReg64 .x0) = value :=
  (congrArg Words.value h.stored.result).trans h.numeric

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem add_code {base : Address} {s : State}
    (pc : s.pc = operationAt .add base)
    (loaded : (imageAt base .add).CodeLoaded s.mem)
    (live : (runDecoded Crypto.BlsFpAdd.ARM64.code s).status = .Running) :
    ∃ events, Replay (imageAt base .add) s Crypto.BlsFpAdd.ARM64.code events
      (runDecoded Crypto.BlsFpAdd.ARM64.code s) ∧
      LinkedExecution (imageAt base) s events (runDecoded Crypto.BlsFpAdd.ARM64.code s) := by
  have checked : Crypto.Poly1305.ARM64.checkStraightLine (Crypto.BlsFpAdd.ARM64.program) 0
      Crypto.BlsFpAdd.ARM64.code = true := by decide +kernel
  have pc' : s.pc = operationAt .add base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨events, walk⟩ := Crypto.Poly1305.ARM64.fragment_replay checked pc' loaded live
  exact ⟨events, walk, replay_linked (routine := Image.add) walk (checkStraightLine_permitted checked)⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem add_run {base : Address} {s : State} (pc : s.pc = operationAt .add base)
    (loaded : (imageAt base .add).CodeLoaded s.mem) (live : s.status = .Running)
    (ops : Crypto.BlsFpAdd.ARM64.Operands s) (valid : (fieldRegion (s.readReg64 .x0)).Valid) :
    let out := runDecoded Crypto.BlsFpAdd.ARM64.code s
    ∃ events, Replay (imageAt base .add) s Crypto.BlsFpAdd.ARM64.code events out ∧
      LinkedExecution (imageAt base) s events out ∧
      Nonempty (ScalarResult s out s.mem
        ((fieldValue s.mem (s.readReg64 .x1) + fieldValue s.mem (s.readReg64 .x2)) % modulus)) := by
  obtain ⟨⟨word, memory, stored, numeric, link, stack, running, ptr, src⟩⟩ :=
    Crypto.BlsFp2Square.ARM64.add_native s ops valid
  obtain ⟨events, trace, walk⟩ := add_code pc loaded (running.trans live)
  have kept : Kept s (runDecoded Crypto.BlsFpAdd.ARM64.code s) := by
    apply Crypto.AES128CTR.ARM64.decoded_register_frame
    decide +kernel
  exact ⟨events, trace, walk, ⟨⟨word, stored, numeric, link, stack, running, ptr, src, kept⟩⟩⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem mul_run {base : Address} {s : State} (pc : s.pc = operationAt .multiply base)
    (loaded : (imageAt base .multiply).CodeLoaded s.mem) (live : s.status = .Running)
    (ops : Crypto.BlsFpMul.ARM64.Operands s) (valid : (fieldRegion (s.readReg64 .x0)).Valid) :
    let out := runDecoded Crypto.BlsFpMul.ARM64.code s
    ∃ events, Replay (imageAt base .multiply) s Crypto.BlsFpMul.ARM64.code events out ∧
      LinkedExecution (imageAt base) s events out ∧
      Nonempty (ScalarResult s out (Crypto.BlsFpMul.ARM64.frameMemory s)
        (Crypto.BlsFpMul.referenceValue (fieldValue s.mem (s.readReg64 .x1))
          (fieldValue s.mem (s.readReg64 .x2)))) := by
  obtain ⟨⟨word, memory, stored, numeric, link, stack, running, ptr, src⟩⟩ :=
    Crypto.BlsFp2Square.ARM64.mul_native s ops valid
  have pc' : s.pc = operationAt .multiply base + BitVec.ofNat 64 0 := by simpa using pc
  have checked := Crypto.BlsFpMul.ARM64.image_decodes
  obtain ⟨events, walk⟩ := Crypto.Poly1305.ARM64.fragment_replay checked pc' loaded (running.trans live)
  obtain ⟨_, _, _, _, _, _, _, _, saved21, saved22⟩ := Crypto.BlsFpMul.ARM64.serial s ops
  let keep := fun n => keptRegister n && n != 21 && n != 22
  have untouched := Crypto.AES128CTR.ARM64.decoded_register_frame keep Crypto.BlsFpMul.ARM64.code s (by decide +kernel)
  have kept : Kept s (runDecoded Crypto.BlsFpMul.ARM64.code s) := by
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem neg_run {base : Address} {s : State} (pc : s.pc = operationAt .negate base)
    (loaded : (imageAt base .negate).CodeLoaded s.mem) (live : s.status = .Running)
    (ops : Crypto.BlsFpNeg.ARM64.Operands s) (valid : (fieldRegion (s.readReg64 .x0)).Valid)
    (input : fieldValue s.mem (s.readReg64 .x1) < modulus) :
    let out := runDecoded Crypto.BlsFpNeg.ARM64.program s
    ∃ events, Replay (imageAt base .negate) s Crypto.BlsFpNeg.ARM64.program events out ∧
      LinkedExecution (imageAt base) s events out ∧
      Nonempty (ScalarResult s out s.mem ((modulus - fieldValue s.mem (s.readReg64 .x1)) % modulus)) := by
  obtain ⟨memory, link, stack, running, numeric⟩ := Crypto.BlsFpNeg.ARM64.serial s ops input
  obtain ⟨events, walk⟩ := Crypto.BlsFpNeg.ARM64.native_trace pc live loaded ops input
  have checked := Crypto.BlsFpNeg.ARM64.image_decodes
  have regs := Crypto.BlsFpNeg.ARM64.frame s
  have values : (Crypto.BlsFpNeg.negateWords (readWords s.mem (s.readReg64 .x1))).value =
      (modulus - fieldValue s.mem (s.readReg64 .x1)) % modulus := by
    unfold Crypto.BlsFpNeg.Result Crypto.BlsFpNeg.reference at numeric
    rw [ofLE_words, ofLE_words] at numeric
    exact numeric
  have kept : Kept s (runDecoded Crypto.BlsFpNeg.ARM64.program s) := by
    apply Crypto.AES128CTR.ARM64.decoded_register_frame
    decide +kernel
  refine ⟨events, walk, replay_linked (routine := Image.negate) walk (checkStraightLine_permitted checked),
    ⟨⟨_, ?_, values, link, stack, running, regs.regs 19#5 (by decide), regs.regs 20#5 (by decide), kept⟩⟩⟩
  rw [memory]
  exact FieldWrite.of_store _ _ _ valid

end Crypto.BlsFp2Inverse.ARM64
