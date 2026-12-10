import Proofs.BlsG1InSubgroup.RISCVWrapperRetirement
import Proofs.BlsG1Double.RISCVLoops

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU Addr reg_put reg_advance pc_put pc_advance memory_advance)
open Crypto.Poly1305.RISCV64 (Op scalar execute)
open Crypto.BlsG1Double.RISCV64 (loop testCycle complete_scan scan_loop)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

inductive Probe where
  | inputZ
  | productZ
  | sum

def Probe.start : Probe → Nat
  | .inputZ => 32
  | .productZ => 92
  | .sum => 280

def Probe.address (p : Probe) (s : CPU) : Addr :=
  match p with
  | .inputZ => s.reg 9 + 96#64
  | .productZ => s.reg 2 + 96#64
  | .sum => s.reg 2 + 144#64

def Probe.args : Probe → List Op
  | .inputZ => [scalar (.addi 29 9 96) 4, scalar (.addi 7 0 6) 2, scalar (.addi 5 0 0) 2]
  | .productZ => [scalar (.addi 29 2 96) 4, scalar (.addi 7 0 6) 2, scalar (.addi 5 0 0) 2]
  | .sum => [scalar (.addi 29 2 144) 4, scalar (.addi 7 0 6) 2, scalar (.addi 5 0 0) 2]

theorem Probe.checked (p : Probe) :
    checkFragment riscvInstructions p.start (p.args.map .core) = true ∧
    checkFragment riscvInstructions (p.start + 8) (testCycle.map .core) = true := by
  cases p <;> decide +kernel

structure ProbeSetup (p : Probe) (s t : CPU) : Prop where
  cursor : t.reg 29 = p.address s
  count : t.reg 7 = 6#64
  acc : t.reg 5 = 0#64
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 8#64

theorem Probe.setup (p : Probe) (s : CPU) : ProbeSetup p s (execute p.args s) := by
  cases p <;> constructor <;>
    simp [Probe.args, Probe.address, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, reg_put, reg_advance, pc_put, pc_advance,
      memory_advance, BitVec.add_assoc]
  all_goals rfl

def Probe.scanned (p : Probe) (s : CPU) : CPU := loop testCycle 6 (execute p.args s)

theorem Probe.scan_result (p : Probe) (s : CPU) :
    (p.scanned s).reg 5 = (readWords s.mem (p.address s)).orReduce ∧
      (p.scanned s).pc = s.pc + 24#64 ∧ (p.scanned s).mem = s.mem := by
  have setup := p.setup s
  have actual := complete_scan (execute p.args s) setup.count setup.acc
  have ⟨data, pc⟩ := scan_loop (execute p.args s) setup.count 6 (by decide)
  refine ⟨?_, ?_, data.memory.trans setup.memory⟩
  · have cursor : (execute p.args s).reg 29#5 = p.address s := setup.cursor
    simpa only [Probe.scanned, cursor, setup.memory] using actual
  · unfold Probe.scanned
    rw [pc]
    simp only [if_true, setup.pc, BitVec.add_assoc]
    rfl

#print axioms Probe.checked
#print axioms Probe.scan_result

end Crypto.BlsG1InSubgroup.RISCV64
