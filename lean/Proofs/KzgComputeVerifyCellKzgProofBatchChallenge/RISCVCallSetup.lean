import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVPointSetup
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Pointers

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 23000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 hiding run
open Crypto.Kzg.FrInverse.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op scalar)


open Crypto.Baseline (Address)

structure CallSetup (s u : CPU) (len : Nat) (input output : Address) : Prop where
  pc : u.pc = s.pc + BitVec.ofNat 64 len
  stack : u.reg 2#5 = s.reg 2#5
  first : u.reg 10#5 = input
  second : u.reg 11#5 = output
  unchanged : u.mem = s.mem
  saved0 : u.reg 9#5 = s.reg 9#5
  saved1 : u.reg 18#5 = s.reg 18#5
  saved2 : u.reg 19#5 = s.reg 19#5
  saved3 : u.reg 20#5 = s.reg 20#5
  saved4 : u.reg 21#5 = s.reg 21#5
  saved5 : u.reg 22#5 = s.reg 22#5
  saved6 : u.reg 23#5 = s.reg 23#5
  saved7 : u.reg 24#5 = s.reg 24#5
  saved8 : u.reg 25#5 = s.reg 25#5
  saved9 : u.reg 26#5 = s.reg 26#5

theorem indicesArgs_effect (s : CPU) (b : Buffers)
    (place : s.reg 22#5 = b.request.base)
    (ptr : s.reg 19#5 = b.cellIndices.data) :
    CallSetup s (run indicesArgs s) 6 b.cellIndices.data (b.request.base + 16#64) := by
  rw [indicesArgs_bytes]
  constructor
  all_goals simp (config := {decide := true}) [indicesArgsOps,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    reg_advance,reg_put,BitVec.add_assoc,ptr,place,show s.reg 0#5 = 0 from reg_zero s]

theorem encodeArgs_effect (s : CPU) (b : Buffers)
    (place : s.reg 22#5 = b.request.base)
    (ptr : s.reg 23#5 = b.challenge) :
    CallSetup s (run encodeArgs s) 6 b.field.base (b.challenge) := by
  rw [encodeArgs_bytes]
  constructor
  all_goals simp (config := {decide := true}) [encodeArgsOps,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    reg_advance,reg_put,BitVec.add_assoc,ptr,place,b.field_base]

theorem parseArgs_effect (s : CPU) (b : Buffers) (base : Address) (i : Nat)
    (place : s.reg 22#5 = b.request.base)
    (ptr : s.reg 20#5 = b.cells.data)
    (cursor : s.reg 26#5 = BitVec.ofNat 64 i)
    (pc : s.pc = base + 288#64) :
    CallSetup s (run parseArgs s) 18 (b.cells.item 2048 i).base (base + BitVec.ofInt 64 riscvCountDelta) ∧
      (run parseArgs s).reg 12#5 = b.values.base := by
  rw [parseArgs_bytes]
  have address : b.cells.data + (BitVec.ofNat 64 i <<< 11) = (b.cells.item 2048 i).base :=
    b.cells.shifted i 11
  have reversed : (BitVec.ofNat 64 i <<< 11) + b.cells.data = (b.cells.item 2048 i).base :=
    (BitVec.add_comm _ _).trans address
  refine ⟨?_,?_⟩
  constructor
  all_goals simp (config := {decide := true}) [parseArgsOps,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    reg_advance,reg_put,BitVec.add_assoc,ptr,place,cursor,reversed,b.values_base,riscvCountDelta,pc]

#print axioms indicesArgs_effect
#print axioms encodeArgs_effect
#print axioms parseArgs_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
