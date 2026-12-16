import Proofs.KzgValidateG1.RISCVScan
import Proofs.BlsG1InSubgroup.RISCVWrapperCalls
import Proofs.BlsFp2Sgn0.RISCVExecute
import Proofs.BlsFp6Mul.RISCVCode

set_option maxRecDepth 22000
set_option maxHeartbeats 4300000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU reg_zero)
open Crypto.KzgValidateG1.Image (riscvInstructions riscvPointDelta riscvOneDelta)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave caller_enter_execution reservedStack savedBase)
open Crypto.BlsFp6Mul.RISCV64 (move)
open Crypto.BlsFp2Sgn0.RISCV64 (execute lift_execute)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)

def pointBase (base : Addr) : Addr := base + BitVec.ofInt 64 riscvPointDelta

def oneBase (base : Addr) : Addr := base + BitVec.ofInt 64 riscvOneDelta

def capture : List Op := (callerEnter 0).map Op.core ++ [move 9 10, move 18 11]

def delegate : List Op := [move 10 9, move 11 18, BlsG1InSubgroup.RISCV64.linkedCall (-14400) 232]

def restore : List Op := (callerLeave 0).map Op.core

def imageDecode : List (Nat × Operation) :=
  (decodeSequence decodeChunk Operation.width (byteLength riscvInstructions) 0 riscvInstructions).getD []

def sites (atOffsets : List Nat) (ops : List Op) : Bool :=
  atOffsets.length == ops.length &&
    (atOffsets.zip ops).all fun pair => instructionAt (some imageDecode) pair.1 == some (.baseline pair.2)

def starts (offset : Nat) (ops : List Op) : List Nat :=
  (ops.scanl (fun p op => p + op.width) offset).take ops.length

def copySetup (y : Bool) : List Operation :=
  [scalar (.auipc 29 12288), scalar (.addi 29 29 (if y then -2022 else -1988)),
    scalar (.addi 29 29 56),
    (if y then scalar (.addi 30 18 48) else .baseline (move 30 18)),
    scalar (.addi 7 0 6) 2]

def copyIteration : List Operation :=
  [scalar (.load .double 28 29 0), scalar (.store .double 28 30 0),
    scalar (.addi 29 29 8) 2, scalar (.addi 30 30 8) 2, scalar (.addi 7 7 (-1)) 2,
    scalar (.branch .ne 7 0 (-14))]

def zeroSetup : List Operation := [scalar (.addi 30 18 96), scalar (.addi 7 0 6) 2]

def zeroIteration : List Operation :=
  [scalar (.store .double 0 30 0), scalar (.addi 30 30 8) 2, scalar (.addi 7 7 (-1)) 2,
    scalar (.branch .ne 7 0 (-8))]

def success : Operation := scalar (.addi 10 0 0) 2

def linkedAt (offset : Nat) (ops : List Operation) : Bool :=
  let pcs := (ops.scanl (fun p op => p + op.width) offset).take ops.length
  (pcs.zip ops).all fun pair => instructionAt (some imageDecode) pair.1 == some pair.2

theorem wrapper_sites :
    sites (starts 0 capture) capture = true ∧
    sites (starts 228 delegate) delegate = true ∧
    sites (starts 198 restore) restore = true ∧
    sites (starts 236 restore) restore = true := by
  decide +kernel

theorem infinity_sites :
    linkedAt 108 (copySetup false) = true ∧ linkedAt 124 copyIteration = true ∧
    linkedAt 142 (copySetup true) = true ∧ linkedAt 160 copyIteration = true ∧
    linkedAt 178 zeroSetup = true ∧ linkedAt 184 zeroIteration = true ∧ linkedAt 196 [success] = true := by
  decide +kernel

structure Captured (s t : CPU) : Prop where
  pc : t.pc = s.pc + 32#64
  stack : t.reg 2#5 = s.reg 2#5 - 112#64
  input : t.reg 9#5 = s.reg 10
  output : t.reg 18#5 = s.reg 11
  gp : t.reg 3#5 = s.reg 3
  tp : t.reg 4#5 = s.reg 4
  memory : t.mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

theorem capture_effect (s : CPU) : Captured s (runDecoded capture s) := by
  obtain ⟨regs, pc, mem⟩ := caller_enter_execution s 0
  let t := Crypto.Poly1305.RISCV64.execute (callerEnter 0) s
  have prepare : execute capture s = execute [move 9 10, move 18 11] t := by
    rw [capture]
    unfold execute
    rw [List.foldl_append]
    exact congrArg (fun z => execute [move 9 10, move 18 11] z) (lift_execute (callerEnter 0) s)
  have changed (r : Crypto.RISCV64.Reg) : t.reg r = (s.put 2#5 (reservedStack s 0)).reg r := by
    unfold CPU.reg
    rw [regs]
  have reg (r : Crypto.RISCV64.Reg) (ne : r ≠ 2#5) : t.reg r = s.reg r := by
    rw [changed, Crypto.RISCV64.reg_put, if_neg ne]
    split
    · rename_i h
      subst r
      exact (reg_zero s).symm
    · rfl
  have stack : t.reg 2#5 = s.reg 2#5 - 112#64 := by
    rw [changed]
    simp [reservedStack]
  change t.pc = _ at pc
  change t.mem = _ at mem
  change Captured s (execute capture s)
  rw [prepare]
  constructor <;> simp (config := {decide := true}) [execute, move, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, pc, stack, reg, mem,
    BitVec.add_assoc, Crypto.Poly1305.RISCV64.scalar]
  exact reg_zero s

#print axioms wrapper_sites
#print axioms infinity_sites
#print axioms capture_effect

end Crypto.KzgValidateG1.RISCV64
