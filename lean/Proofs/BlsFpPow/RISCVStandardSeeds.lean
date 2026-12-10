import Proofs.BlsFpPow.RISCVStandardEntry
import Proofs.BlsFpPow.RISCVCopy

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute)

open Crypto.RISCV64 (Addr CPU Reg reg_put reg_zero reg_advance)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)

def oneAddress (base : Addr) : Addr := base + BitVec.ofInt 64 Crypto.BlsFpPow.Standard.riscvOneDelta

inductive OneSite where
  | table | zero

def OneSite.offset : OneSite → Nat
  | .table => 60
  | .zero => 190

def OneSite.remainder : OneSite → Addr
  | .table => -932
  | .zero => -1062

def OneSite.destination : OneSite → Addr
  | .table => 48
  | .zero => 0

def OneSite.width : OneSite → Nat
  | .table => 4
  | .zero => 2

def OneSite.prepare (site : OneSite) : List Op :=
  [.core (scalar (.auipc 29 (-8192#64)) 4), .core (scalar (.addi 29 29 site.remainder) 4),
   .core (scalar (.addi 29 29 56#64) 4),
   .core (match site with
     | .table => scalar (.addi 30 2 48#64) 4
     | .zero => scalar (.add 30 0 2) 2),
   .core (scalar (.addi 7 0 6#64) 2)]

def inputPointers : List Op :=
  [.core (scalar (.add 29 0 10) 2), .core (scalar (.addi 30 2 96#64) 4), .core (scalar (.addi 7 0 6#64) 2)]

set_option maxRecDepth 17000 in
theorem seed_sites :
    [60, 64, 68, 72, 76].map parse = OneSite.table.prepare.map some ∧
    [96, 98, 102].map parse = inputPointers.map some ∧
    [190, 194, 198, 202, 204].map parse = OneSite.zero.prepare.map some := by
  decide +kernel

structure PreparedSeed (s t : CPU) (length : Nat) (sourceAddress destinationAddress : Addr) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 length
  src : source t = sourceAddress
  dst : target t = destinationAddress
  count : t.reg 7#5 = 6#64
  stack : t.reg 2#5 = s.reg 2#5
  destination : t.reg 9#5 = s.reg 9#5
  exponent : t.reg 18#5 = s.reg 18#5
  input : t.reg 10#5 = s.reg 10#5
  memory : t.mem = s.mem

private theorem advanced_pc (s : CPU) (n : Nat) : (s.advance n).pc = s.pc + BitVec.ofNat 64 n := rfl
private theorem advanced_memory (s : CPU) (n : Nat) : (s.advance n).mem = s.mem := rfl
private theorem written_pc (s : CPU) (r : Reg) (value : Addr) : (s.put r value).pc = s.pc := rfl
private theorem written_memory (s : CPU) (r : Reg) (value : Addr) : (s.put r value).mem = s.mem := rfl

set_option maxRecDepth 14000 in
theorem one_pointers (site : OneSite) (s : CPU) (base : Addr) (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    PreparedSeed s (execute site.prepare s) (14 + site.width) (oneAddress base) (s.reg 2#5 + site.destination) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [execute, OneSite.prepare, OneSite.remainder, OneSite.destination,
      OneSite.width, OneSite.offset, Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      source, target, advanced_pc, advanced_memory, written_pc, written_memory, reg_advance, reg_put, reg_zero, oneAddress, pc, BitVec.add_assoc]
  all_goals try rfl

set_option maxRecDepth 13000 in
theorem input_pointers (s : CPU) :
    PreparedSeed s (execute inputPointers s) 8 (s.reg 10#5) (s.reg 2#5 + 96#64) := by
  constructor <;>
    simp (config := {decide := true}) [execute, inputPointers, Op.step, scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, source, target, advanced_pc, advanced_memory, written_pc, written_memory, reg_advance, reg_put, reg_zero, BitVec.add_assoc]
  all_goals try rfl

end Crypto.BlsFpPow.RISCV64.Standard
