import Proofs.Ed25519Sign.Stage
import Proofs.Ed25519Sign.RISCV64Image
import Proofs.SHA512Block.RISCV64WideFrame

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (CPU Instruction Reg)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (wideFrameOp)

private def move (destination source : Reg) : Op := scalar (.add destination 0 source) 2
private def add (destination source : Reg) (displacement : BitVec 64) (length : Nat) : Op :=
  scalar (.addi destination source displacement) length
private def page (destination : Reg) : Op := scalar (.auipc destination 8192#64) 4

def stageIndex : Stage → Nat
  | .expand => 14
  | .publicMultiply => 21
  | .publicEncode => 26
  | .nonceHash => 29
  | .nonceReduce => 34
  | .nonceMultiply => 37
  | .nonceEncode => 42
  | .challengeHash => 45
  | .challengeReduce => 50
  | .challengeMultiply => 53
  | .unscale => 58
  | .scalarAdd => 63

def stageStart : Stage → Nat
  | .expand => 48
  | .publicMultiply => 68
  | .publicEncode => 84
  | .nonceHash => 92
  | .nonceReduce => 106
  | .nonceMultiply => 114
  | .nonceEncode => 130
  | .challengeHash => 138
  | .challengeReduce => 152
  | .challengeMultiply => 160
  | .unscale => 172
  | .scalarAdd => 186

def stageTarget : Stage → Nat
  | .expand => 784
  | .publicMultiply | .nonceMultiply => 2656
  | .publicEncode | .nonceEncode => 3856
  | .nonceHash | .challengeHash => 928
  | .nonceReduce | .challengeReduce => 1056
  | .challengeMultiply | .unscale => 1248
  | .scalarAdd => 2416

def stageSetup : Stage → List Op
  | .expand => [move 8 11, move 9 12, page 18, add 18 18 (-0x7ec#64) 4, add 0 0 0 2, move 11 2]
  | .publicMultiply => [move 10 2, page 11, add 11 11 (-0x776#64) 4, add 12 2 352 2]
  | .publicEncode => [add 11 2 96 2, add 10 2 352 2]
  | .nonceHash => [add 10 2 32 2, add 11 18 264 4, move 12 8, add 13 2 128 2]
  | .nonceReduce => [add 11 2 256 2, add 10 2 128 2]
  | .nonceMultiply => [add 10 2 256 2, page 11, add 11 11 (-0x7a4#64) 4, add 12 2 352 2]
  | .nonceEncode => [add 11 2 64 2, add 10 2 352 2]
  | .challengeHash => [add 10 2 64 2, add 11 18 272 4, move 12 8, add 13 2 192 2]
  | .challengeReduce => [add 11 2 288 2, add 10 2 192 2]
  | .challengeMultiply => [move 10 2, add 11 2 288 2, move 12 18, add 13 2 320 2]
  | .unscale => [add 10 2 320 2, add 11 18 72 4, move 12 18, add 13 2 128 2]
  | .scalarAdd => [add 10 2 256 2, add 11 2 128 2, move 12 18, add 13 9 32 4]

def stageLength : Stage → Nat
  | .expand => 16
  | .publicMultiply | .nonceMultiply => 12
  | .publicEncode | .nonceEncode | .nonceReduce | .challengeReduce => 4
  | .nonceHash | .challengeHash | .unscale | .scalarAdd => 10
  | .challengeMultiply => 8

def stageSite (stage : Stage) := stageStart stage + stageLength stage

private def stageCall (stage : Stage) : Op :=
  .core (.core (.jal 1#5 (BitVec.ofNat 64 (stageTarget stage) - BitVec.ofNat 64 (stageSite stage))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem stage_decodes (stage : Stage) :
    ((image.drop (stageIndex stage)).take ((stageSetup stage).length + 1)).mapM decodeChunk =
      some (stageSetup stage ++ [stageCall stage]) := by
  cases stage <;> decide +kernel

def save := (callerEnter 480).zipIdx.map fun (op, index) =>
  if index = 0 ∨ 5 ≤ index then wideFrameOp op else op

def restore := (callerLeave 480).zipIdx.map fun (op, index) =>
  if 4 ≤ index then wideFrameOp op else op

set_option maxRecDepth 10000 in
theorem frame_decodes :
    (image.take 14).mapM decodeChunk = some save ∧
    (image.drop 77).mapM decodeChunk = some restore := by
  decide +kernel

def arguments (s : CPU) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  (s.reg 10, s.reg 11, s.reg 12, s.reg 13)

def stageArguments (stage : Stage) (s : CPU) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let message := s.reg 8
  let signature := s.reg 9
  let modulus := s.reg 18
  let sp := s.reg 2
  match stage with
  | .expand => (s.reg 10, sp, s.reg 12, s.reg 13)
  | .publicMultiply => (sp, s.pc + 6284, sp + 352, s.reg 13)
  | .publicEncode => (sp + 352, sp + 96, s.reg 12, s.reg 13)
  | .nonceHash => (sp + 32, modulus + 264, message, sp + 128)
  | .nonceReduce => (sp + 128, sp + 256, s.reg 12, s.reg 13)
  | .nonceMultiply => (sp + 256, s.pc + 6238, sp + 352, s.reg 13)
  | .nonceEncode => (sp + 352, sp + 64, s.reg 12, s.reg 13)
  | .challengeHash => (sp + 64, modulus + 272, message, sp + 192)
  | .challengeReduce => (sp + 192, sp + 288, s.reg 12, s.reg 13)
  | .challengeMultiply => (sp, sp + 288, modulus, sp + 320)
  | .unscale => (sp + 320, modulus + 72, modulus, sp + 128)
  | .scalarAdd => (sp + 256, sp + 128, modulus, signature + 32)

set_option maxHeartbeats 2500000 in
theorem stage_arguments (stage : Stage) (s : CPU) :
    let t := execute (stageSetup stage) s
    arguments t = stageArguments stage s ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem ∧
    t.pc = s.pc + BitVec.ofNat 64 (stageLength stage) := by
  cases stage <;> simp (config := {decide := true}) [execute, stageSetup, stageArguments, arguments,
    stageLength, move, add, page, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.reg, CPU.put, CPU.advance,
    BitVec.add_assoc]

theorem stage_saved_arguments (stage : Stage) (s : CPU) :
    let t := execute (stageSetup stage) s
    (t.reg 8, t.reg 9, t.reg 18) =
      match stage with
      | .expand => (s.reg 11, s.reg 12, s.pc + 6168)
      | _ => (s.reg 8, s.reg 9, s.reg 18) := by
  cases stage <;> simp (config := {decide := true}) [execute, stageSetup, move, add, page, scalar,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

#print axioms stage_decodes
#print axioms frame_decodes
#print axioms stage_arguments
#print axioms stage_saved_arguments

end Crypto.Ed25519.Sign.RISCV64
