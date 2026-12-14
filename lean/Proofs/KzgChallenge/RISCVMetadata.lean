import Proofs.KzgChallenge.RISCVFetched
import Proofs.KzgChallenge.Workspace

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction CPU.advance CPU.put CPU.write reg_write reg_advance)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)

abbrev scalar := liftInstruction

def moveArguments : List Op := [
  scalar ⟨.add 9 0 13, 2⟩, scalar ⟨.add 18 0 10, 2⟩,
  scalar ⟨.add 19 0 11, 2⟩, scalar ⟨.addi 20 12 8, 4⟩]

def metadataCode : List Op := [
  .core (.core (.lui 5 0x20000)), scalar ⟨.addi 5 5 128, 4⟩, scalar ⟨.store .double 5 20 0, 4⟩,
  scalar ⟨.addi 5 0 24, 2⟩, scalar ⟨.store .double 5 20 8, 4⟩,
  .core (.core (.lui 5 0x20000)), scalar ⟨.addi 5 5 80, 4⟩, scalar ⟨.store .double 5 20 16, 4⟩]

def domainCode : List Op := [
  scalar ⟨.auipc 6 0x3000, 4⟩, scalar ⟨.addi 6 6 0x50c, 4⟩,
  scalar ⟨.load .double 5 6 0, 4⟩, scalar ⟨.store .double 5 20 24, 4⟩,
  scalar ⟨.load .double 5 6 8, 4⟩, scalar ⟨.store .double 5 20 32, 4⟩,
  scalar ⟨.store .double 0 20 40, 4⟩,
  scalar ⟨.addi 5 0 16, 2⟩, scalar ⟨.slli 5 5 48, 2⟩, scalar ⟨.store .double 5 20 48, 4⟩]

def blobArgs : List Op := [
  scalar ⟨.addi 13 20 56, 4⟩, scalar ⟨.add 14 0 18, 2⟩, .core (.core (.lui 15 0x20000))]

def commitmentArgs : List Op :=
  [scalar ⟨.add 14 0 19, 2⟩, scalar ⟨.addi 15 0 48, 4⟩]

def calleeArgs (hash : Bool) : List Op := [
  scalar ⟨.add (if hash then 10 else 11) 0 (if hash then 20 else 9), 2⟩,
  .core (.core (.lui 5 0x20000)), scalar ⟨.addi 5 5 128, 4⟩, scalar ⟨.add (if hash then 11 else 10) 20 5, 4⟩]

theorem exact_entry_parts (image : Image) :
    ((image.chunks.drop 18).take 25).mapM decodeChunk =
      some (moveArguments ++ metadataCode ++ domainCode ++ blobArgs) := by
  cases image <;> decide +kernel

theorem exact_commitment_args (image : Image) :
    fragmentOps image .toCommitment = commitmentArgs := by cases image <;> decide +kernel

theorem exact_callee_args (image : Image) :
    fragmentOps image .hashArgs = calleeArgs true ∧ fragmentOps image .digestArgs = calleeArgs false := by
  cases image <;> decide +kernel

def annotated (s : CPU) : CPU :=
  let p := s.reg 20#5
  let m := ((s.mem.write64 p 131200#64).write64 (p + 8#64) 24#64).write64 (p + 16#64) 131152#64
  ((s.advance 30).put 5#5 131152#64).write m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem metadata_effect (s : CPU) :
    execute metadataCode s = annotated s := by
  simp (config := {decide := true}) [execute, metadataCode, scalar, liftInstruction, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, annotated]
  simp [CPU.advance, CPU.put, CPU.write, BitVec.add_assoc, Vector.set_set]

def savedArgs (s : CPU) : CPU :=
  ((((s.advance 10).put 9#5 (s.reg 13#5)).put 18#5 (s.reg 10#5)).put 19#5 (s.reg 11#5)).put 20#5 (s.reg 12#5 + 8#64)

theorem move_argument_effect (s : CPU) : execute moveArguments s = savedArgs s := by
  simp (config := {decide := true}) [execute, moveArguments, savedArgs, scalar, liftInstruction, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_zero]
  all_goals simp (config := {decide := true}) [CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc, Vector.getElem_set]

def readyBlob (s : CPU) : CPU :=
  (((s.advance 10).put 13#5 (s.reg 20#5 + 56#64)).put 14#5 (s.reg 18#5)).put 15#5 131072#64

theorem blob_argument_effect (s : CPU) : execute blobArgs s = readyBlob s := by
  simp (config := {decide := true}) [execute, blobArgs, readyBlob, scalar, liftInstruction, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_zero]
  all_goals simp (config := {decide := true}) [CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc, Vector.getElem_set]

def readyCommitment (s : CPU) : CPU :=
  ((s.advance 6).put 14#5 (s.reg 19#5)).put 15#5 48#64

theorem commitment_argument_effect (s : CPU) : execute commitmentArgs s = readyCommitment s := by
  simp (config := {decide := true}) [execute, commitmentArgs, readyCommitment, scalar, liftInstruction, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_zero]
  all_goals simp (config := {decide := true}) [CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc, Vector.getElem_set]

def readyCallee (s : CPU) (hash : Bool) : CPU :=
  (((s.advance 14).put (if hash then 10#5 else 11#5) (s.reg (if hash then 20#5 else 9#5))).put 5#5 131200#64).put (if hash then 11#5 else 10#5)
    (s.reg 20#5 + 131200#64)

theorem callee_argument_effect (s : CPU) (hash : Bool) : execute (calleeArgs hash) s = readyCallee s hash := by
  cases hash <;> simp (config := {decide := true}) [execute, calleeArgs, readyCallee, scalar, liftInstruction, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]
  all_goals
    have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
    simp [CPU.advance, CPU.put, BitVec.add_assoc, Vector.set_set, zero]

end Crypto.Kzg.Challenge.RISCV64
