import Proofs.BlsG2Compress.RISCVProgram
import Proofs.BlsFp2Sgn0.RISCVBody

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (address move)

def Callee.base (child : Callee) (base : Addr) : Addr := base + BitVec.ofInt 64 child.delta

def Callee.resume (child : Callee) (base : Addr) : Addr := base + BitVec.ofNat 64 (child.offset + 4)

def Callee.argumentBytes : Callee → Nat
  | .affine | .toHigh | .signBit => 4
  | .toLow => 6

def Callee.first : Callee → CPU → Addr
  | .affine => fun s => s.reg 9#5
  | .toHigh => fun s => s.reg 18#5
  | .toLow => fun s => s.reg 18#5 + 48#64
  | .signBit => fun s => s.reg 2#5 + 192#64

def Callee.second : Callee → CPU → Addr
  | .affine | .toLow => fun s => s.reg 2#5
  | .toHigh => fun s => s.reg 2#5 + 48#64
  | .signBit => fun s => s.reg 2#5 + 96#64

def prepared (child : Callee) (s : CPU) := execute child.arguments s

def entered (child : Callee) (s : CPU) := child.call.step (prepared child s)

structure Prepared (child : Callee) (s t : CPU) : Prop where
  first : t.reg 10#5 = child.first s
  second : t.reg 11#5 = child.second s
  stack : t.reg 2#5 = s.reg 2#5
  input : t.reg 9#5 = s.reg 9#5
  output : t.reg 18#5 = s.reg 18#5
  mask : t.reg 19#5 = s.reg 19#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 child.argumentBytes

set_option maxRecDepth 15000 in
theorem prepare_effect (child : Callee) (s : CPU) : Prepared child s (prepared child s) := by
  have zero := Crypto.RISCV64.reg_zero s
  cases child <;> constructor <;>
    simp (config := {decide := true}) [prepared, Callee.arguments, Callee.argumentBytes, Callee.first, Callee.second,
      execute, move, address, insn, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, reg_put, reg_advance, reg_zero, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_advance, BitVec.add_assoc, zero]
  all_goals exact reg_zero _

theorem call_effect (child : Callee) (base : Addr) (s : CPU) (pc : s.pc = base + BitVec.ofNat 64 child.offset) :
    child.call.step s = {s.put 1#5 (child.resume base) with pc := child.base base} := by
  change {s.put 1#5 (s.pc + 4#64) with pc := s.pc + BitVec.ofInt 64 (child.delta-child.offset)} = _
  have relative : s.pc + BitVec.ofInt 64 (child.delta-child.offset) = child.base base := by
    rw [pc, Callee.base, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 2
    omega
  have back : s.pc + 4#64 = child.resume base := by
    rw [pc, Callee.resume, BitVec.ofNat_add, BitVec.add_assoc]
  rw [relative, back]

structure Entered (root : Addr) (child : Callee) (s t : CPU) : Prop where
  first : t.reg 10#5 = child.first s
  second : t.reg 11#5 = child.second s
  stack : t.reg 2#5 = s.reg 2#5
  input : t.reg 9#5 = s.reg 9#5
  output : t.reg 18#5 = s.reg 18#5
  mask : t.reg 19#5 = s.reg 19#5
  memory : t.mem = s.mem
  pc : t.pc = child.base root
  link : t.reg 1#5 = child.resume root

theorem enter_effect (child : Callee) (root : Addr) (s : CPU)
    (pc : s.pc = root + BitVec.ofNat 64 (child.offset - child.argumentBytes)) : Entered root child s (entered child s) := by
  have args := prepare_effect child s
  have complete : child.offset - child.argumentBytes + child.argumentBytes = child.offset := by cases child <;> decide
  have atSite : (prepared child s).pc = root + BitVec.ofNat 64 child.offset := by
    rw [args.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, complete]
  rw [entered, call_effect child root _ atSite]
  have reg (r : Crypto.RISCV64.Reg) :
      ({(prepared child s).put 1#5 (child.resume root) with pc := child.base root} : CPU).reg r =
        ((prepared child s).put 1#5 (child.resume root)).reg r := rfl
  constructor
  · rw [reg]; simpa (config := {decide := true}) only [reg_put] using args.first
  · rw [reg]; simpa (config := {decide := true}) only [reg_put] using args.second
  · rw [reg]; simpa (config := {decide := true}) only [reg_put] using args.stack
  · rw [reg]; simpa (config := {decide := true}) only [reg_put] using args.input
  · rw [reg]; simpa (config := {decide := true}) only [reg_put] using args.output
  · rw [reg]; simpa (config := {decide := true}) only [reg_put] using args.mask
  · exact args.memory
  · rfl
  · rw [reg]; simp (config := {decide := true}) [reg_put]

end Crypto.BlsG2Compress.RISCV64
