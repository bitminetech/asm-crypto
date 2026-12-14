import Proofs.BlsFp2Sqrt.ARMDispatch
import Proofs.BlsFp2Inverse.ARMStable
import Proofs.BlsFp2SquareStandard.ARMLeaf

namespace Crypto.BlsFp2Sqrt.ARM64

open Crypto.BlsFp2Inverse.ARM64 (keptRegister Kept)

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
theorem addition_run {base : Address} {s : State} (pc : s.pc = addAt base)
    (loaded : (imageAt base .addition).CodeLoaded s.mem) (live : s.status = .Running)
    (ops : Operands (runDecoded entryMoves s))
    (left : fieldValue s.mem (s.readReg64 .x0) < modulus)
    (right : fieldValue s.mem (s.readReg64 .x1) < modulus)
    (valid : (Crypto.BlsFp2Mul.fieldRegion (s.readReg64 .x2)).Valid) :
    let out := runDecoded fullCode s
    ∃ events, Replay (imageAt base .addition) s fullCode events out ∧
      LinkedExecution (imageAt base) s events out ∧
      Nonempty (ScalarResult s out s.mem (s.readReg64 .x2)
        ((fieldValue s.mem (s.readReg64 .x0) + fieldValue s.mem (s.readReg64 .x1)) % modulus)) := by
  obtain ⟨⟨word, _, stored, numeric, link, stack, running, _, ptr, src⟩⟩ :=
    Crypto.BlsFp2SquareStandard.ARM64.add_native s ops left right valid
  have checked : Crypto.Poly1305.ARM64.checkStraightLine Crypto.BlsFpAdd.ARM64.Standard.program 0 fullCode = true := by decide +kernel
  have pc' : s.pc = addAt base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨events, walk⟩ := Crypto.Poly1305.ARM64.fragment_replay checked pc' loaded (running.trans live)
  have kept : Kept s (runDecoded fullCode s) := by
    apply Crypto.AES128CTR.ARM64.decoded_register_frame
    decide +kernel
  exact ⟨events, walk, replay_linked (routine := Image.addition) walk (checkStraightLine_permitted checked),
    ⟨⟨word, stored, numeric, link, stack, running, ptr, src, kept⟩⟩⟩

open Crypto.BlsFpMul.ARM64 in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem product_run {base : Address} {s : State} (pc : s.pc = mulAt base)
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
  have pc' : s.pc = mulAt base + BitVec.ofNat 64 0 := by simpa using pc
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


end Crypto.BlsFp2Sqrt.ARM64
