import Proofs.BlsFastAggregateVerifyCached.Zero
import Proofs.BlsFastAggregateVerifyCached.RISCVNext
import Proofs.BlsG1Double.RISCVLoops

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Scan

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations)
open Crypto.BlsCoreVerifyPoint.RISCV64 (scalar)
open Crypto.BlsG1Double.RISCV64 (loop testCycle scan_loop complete_scan)
open Crypto.BlsFpNeg.ARM64 (readWords)

def prefixCode := [scalar (.addi 29 2 96) 4,scalar (.addi 7 0 6) 2,scalar (.addi 5 0 0) 2]
def bodyCode := testCycle.map Op.core
def tailCode := [scalar (.branch .eq 5 0 18) 4]

theorem checked :
    checkFragment 386 prefixCode = true ∧ checkFragment 394 bodyCode = true ∧
    checkFragment 410 tailCode = true := by decide +kernel

def prepared (s : CPU) := runDecoded prefixCode s
def scanned (s : CPU) := loop testCycle 6 (prepared s)
def tested (s : CPU) := runDecoded tailCode (scanned s)

theorem start (s : CPU) :
    let t := prepared s
    t.reg 29#5 = s.reg 2#5+96#64 ∧ t.reg 7#5 = 6#64 ∧ t.reg 5#5 = 0#64 ∧
    t.pc = s.pc+8#64 ∧ t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ Shift.Stable s t := by
  simp (config := {decide := true}) [prepared,prefixCode,runDecoded,scalar,Shift.Stable,Crypto.Poly1305.RISCV64.scalar,
    Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]

theorem scan_result (s : CPU) :
    (scanned s).reg 5#5 = (readWords s.mem (s.reg 2#5+96#64)).orReduce ∧
    (scanned s).pc = s.pc+24#64 ∧ (scanned s).mem = s.mem := by
  obtain ⟨src,num,zero,pc,mem,_⟩ := start s
  obtain ⟨data,site⟩ := scan_loop (prepared s) num 6 le_rfl
  refine ⟨?_,?_,data.memory.trans mem⟩
  · rw [scanned,complete_scan _ num zero,src,mem]
  · rw [scanned,site,if_pos rfl,pc,BitVec.add_assoc];rfl

theorem final_step (s : CPU) :
    runDecoded tailCode s = {s with pc := s.pc + if s.reg 5#5 = 0#64 then 18#64 else 4#64} := by
  by_cases h : s.regs[5] = 0#64
  all_goals simp (config := {decide := true}) [tailCode,runDecoded,scalar,Crypto.Poly1305.RISCV64.scalar,
    Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,h]

#print axioms checked
#print axioms start
#print axioms scan_result
#print axioms final_step

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Scan
