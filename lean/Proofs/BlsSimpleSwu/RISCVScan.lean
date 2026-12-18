import Proofs.BlsSimpleSwu.RISCVStatusBranch
import Proofs.BlsG2Add.RISCVFillNative
import Proofs.BlsG2Double.RISCVLoopPath

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsG2Double.RISCV64 (aesOps loop testCycle scan_loop complete_scan)
open Crypto.BlsG2Add.RISCV64 (loop_keeps_reg)
open Crypto.BlsFp6Neg (readFp2)

theorem setup_decode : scanSetup = [insn (.addi 29 2 288) 4, insn (.addi 7 0 12) 2,
    insn (.addi 5 0 0) 2] := by decide +kernel

theorem scan_cycle : scanBody = aesOps testCycle := by decide +kernel

theorem scan_branch : scanTest = [insn (.branch .ne 5 0 38) 4] := by decide +kernel

def scanStart (s : CPU) := execute scanSetup s
def scanned (s : CPU) := loop testCycle 12 (scanStart s)

structure ScanInit (s t : CPU) : Prop where
  pc : t.pc = s.pc + 8#64
  cursor : t.reg 29#5 = s.reg 2#5 + 288#64
  count : t.reg 7#5 = 12#64
  acc : t.reg 5#5 = 0#64
  memory : t.mem = s.mem
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 9#5 = s.reg 9#5
  input : t.reg 18#5 = s.reg 18#5
  table : t.reg 19#5 = s.reg 19#5

theorem scan_init (s : CPU) : ScanInit s (scanStart s) := by
  rw [scanStart, setup_decode]
  constructor <;> simp (config := {decide := true}) [execute, insn, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, reg_put, pc_put, pc_advance, reg_advance, BitVec.add_assoc]

def zeroOr (s : CPU) : Addr :=
  let d := readFp2 s.mem (s.reg 2#5 + 288#64)
  d.c0.orReduce ||| d.c1.orReduce

structure ScanFacts (s t : CPU) : Prop where
  pc : t.pc = s.pc + 24#64
  reduced : t.reg 5#5 = zeroOr s
  memory : t.mem = s.mem
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 9#5 = s.reg 9#5
  input : t.reg 18#5 = s.reg 18#5
  table : t.reg 19#5 = s.reg 19#5

theorem scan_effect (s : CPU) : ScanFacts s (scanned s) := by
  have a := scan_init s
  have b := scan_loop _ a.count 12 (by decide)
  unfold scanned
  constructor
  · rw [b.2, if_pos rfl, a.pc, BitVec.add_assoc]; rfl
  · rw [complete_scan _ a.count a.acc, a.memory, a.cursor]; rfl
  · exact b.1.memory.trans a.memory
  · exact (loop_keeps_reg _ _ _ (by decide) _).trans a.stack
  · exact (loop_keeps_reg _ _ _ (by decide) _).trans a.output
  · exact (loop_keeps_reg _ _ _ (by decide) _).trans a.input
  · exact (loop_keeps_reg _ _ _ (by decide) _).trans a.table

theorem route_zero (s : CPU) :
    execute scanTest s = s.advance (if s.reg 5#5 = 0 then 4 else 38) := by
  rw [scan_branch]
  simp [execute, insn, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken]
  split <;> simp_all [CPU.reg, CPU.advance]

#print axioms setup_decode
#print axioms scan_cycle
#print axioms scan_branch
#print axioms scan_init
#print axioms scan_effect
#print axioms route_zero

end Crypto.BlsSimpleSwu.RISCV64
