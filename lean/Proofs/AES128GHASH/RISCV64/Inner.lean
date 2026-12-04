import Models.AES128GHASHImage
import Reference.AES128GHASH.Nist
import Proofs.AES128CTR.RISCV64Code

open AES128GHASH.Image

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat := 4) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def maskBytes : Array UInt8 := #[0x13, 0x5f, 0xf7, 0x43]

def tail : List Op :=
  [scalar (.slli 14 14 1) 2, scalar (.srli 5 15 63), scalar (.or 14 14 5),
   scalar (.slli 15 15 1) 2, scalar (.and 5 28 30), scalar (.xor 6 6 5),
   scalar (.and 5 29 30), scalar (.xor 7 7 5), scalar (.andi 30 29 1),
   .core (.core (.core (.sub 30 0 30))),
   scalar (.slli 5 28 63), scalar (.srli 29 29 1), scalar (.or 29 29 5),
   scalar (.srli 28 28 1), scalar (.and 5 9 30), scalar (.xor 28 28 5)]

theorem body_decodes :
    (riscv64.lookup 0x208 = some maskBytes) ∧
    ((riscv64.filter fun (off, _) => 0x20c ≤ off && off < 0x248).map Prod.snd).mapM decodeChunk = some tail := by
  decide +kernel

def runDecoded (code : List Op) (s : CPU) : CPU := code.foldl (fun cpu op => op.step cpu) s

/-- The missing scalar SRAI instruction, with the register/shift fields of the exact word. -/
def execMask (s : CPU) : CPU := (s.advance 4).put 30#5 ((s.reg 14#5).sshiftRight 63)

def limbsState (s : CPU) : LimbsState :=
  ⟨⟨s.reg 14#5, s.reg 15#5⟩, ⟨s.reg 6#5, s.reg 7#5⟩, ⟨s.reg 28#5, s.reg 29#5⟩⟩

private def shiftCode : List Op :=
  [scalar (.slli 14 14 1) 2, scalar (.srli 5 15 63), scalar (.or 14 14 5),
   scalar (.slli 15 15 1) 2]

private def addCode : List Op :=
  [scalar (.and 5 28 30), scalar (.xor 6 6 5), scalar (.and 5 29 30), scalar (.xor 7 7 5)]

private def keyCode : List Op :=
  [scalar (.andi 30 29 1), .core (.core (.core (.sub 30 0 30))),
   scalar (.slli 5 28 63), scalar (.srli 29 29 1), scalar (.or 29 29 5),
   scalar (.srli 28 28 1), scalar (.and 5 9 30), scalar (.xor 28 28 5)]

private theorem split_code : tail = shiftCode ++ addCode ++ keyCode := rfl

private theorem run_append (s : CPU) (a b : List Op) :
    runDecoded (a ++ b) s = runDecoded b (runDecoded a s) := by
  simp [runDecoded, List.foldl_append]

private def inputLimbs (s : CPU) : Limbs := ⟨s.reg 14#5, s.reg 15#5⟩
private def accumLimbs (s : CPU) : Limbs := ⟨s.reg 6#5, s.reg 7#5⟩
private def keyLimbs (s : CPU) : Limbs := ⟨s.reg 28#5, s.reg 29#5⟩

set_option maxHeartbeats 2500000 in
private theorem shifted_input (s : CPU) :
    let out := runDecoded shiftCode (execMask s)
    inputLimbs out = shiftInput (inputLimbs s) ∧ accumLimbs out = accumLimbs s ∧
      keyLimbs out = keyLimbs s ∧ out.reg 30#5 = (inputLimbs s).high.sshiftRight 63 ∧
      out.reg 9#5 = s.reg 9#5 ∧ out.mem = s.mem ∧ out.pc = s.pc + 16#64 := by
  simp (config := {decide := true}) [shiftCode, execMask, shiftInput, runDecoded, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    inputLimbs, accumLimbs, keyLimbs, BitVec.add_assoc]

set_option maxHeartbeats 2500000 in
private theorem added_product (s : CPU) :
    let out := runDecoded addCode s
    inputLimbs out = inputLimbs s ∧ keyLimbs out = keyLimbs s ∧
      accumLimbs out = ⟨(accumLimbs s).high ^^^ ((keyLimbs s).high &&& s.reg 30#5),
        (accumLimbs s).low ^^^ ((keyLimbs s).low &&& s.reg 30#5)⟩ ∧
      out.reg 9#5 = s.reg 9#5 ∧ out.mem = s.mem ∧ out.pc = s.pc + 16#64 := by
  simp (config := {decide := true}) [addCode, runDecoded, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    inputLimbs, accumLimbs, keyLimbs, BitVec.add_assoc]

set_option maxHeartbeats 2500000 in
private theorem reduced_key (s : CPU) (constant : s.reg 9#5 = 0xe100000000000000#64) :
    let out := runDecoded keyCode s
    inputLimbs out = inputLimbs s ∧ accumLimbs out = accumLimbs s ∧ keyLimbs out = shiftKey (keyLimbs s) ∧
      out.mem = s.mem ∧ out.pc = s.pc + 32#64 := by
  simp (config := {decide := true}) [keyCode, shiftKey, constant, BitVec.or_comm, runDecoded, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    inputLimbs, accumLimbs, keyLimbs, BitVec.add_assoc]

theorem body_effect (s : CPU) (constant : s.reg 9#5 = 0xe100000000000000#64) :
    let out := runDecoded tail (execMask s)
    limbsState out = step (limbsState s) ∧ out.mem = s.mem ∧ out.pc = s.pc + 64#64 := by
  let afterShift := runDecoded shiftCode (execMask s)
  let afterSum := runDecoded addCode afterShift
  let out := runDecoded keyCode afterSum
  obtain ⟨xShift, acc0, v0, mask, redShift, shiftMem, shiftPC⟩ := shifted_input s
  obtain ⟨xSum, vSum, accSum, redSum, sumMem, sumPC⟩ := added_product afterShift
  obtain ⟨xFinal, accFinal, vFinal, finalMem, finalPC⟩ :=
    reduced_key afterSum (redSum.trans (redShift.trans constant))
  rw [split_code, run_append, run_append]
  change limbsState out = _ ∧ out.mem = _ ∧ out.pc = _
  refine ⟨?_, finalMem.trans (sumMem.trans shiftMem), ?_⟩
  · change LimbsState.mk (inputLimbs out) (accumLimbs out) (keyLimbs out) =
      step (LimbsState.mk (inputLimbs s) (accumLimbs s) (keyLimbs s))
    have x : inputLimbs out = shiftInput (inputLimbs s) := xFinal.trans (xSum.trans xShift)
    have v : keyLimbs out = shiftKey (keyLimbs s) := vFinal.trans (congrArg shiftKey (vSum.trans v0))
    have previousSum : accumLimbs afterShift = accumLimbs s := acc0
    have previousKey : keyLimbs afterShift = keyLimbs s := v0
    have previousMask : afterShift.reg 30#5 = (inputLimbs s).high.sshiftRight 63 := mask
    have updated := accFinal.trans accSum
    rw [previousSum, previousKey, previousMask] at updated
    have z : accumLimbs out = selectLimbs (inputLimbs s) (keyLimbs s) (accumLimbs s) := updated
    simp only [step, x, v, z]
  · rw [finalPC, sumPC, shiftPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl

#print axioms body_effect
end AES128GHASH.RV64
