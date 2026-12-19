import Proofs.BlsFastVerify.X86Prologue

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastVerify.X86_64.Wrapper

open Crypto.BlsFastVerify.Image
open Crypto.Baseline (Address)
open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_observations_length)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)


def writeOp : List Instr := clear
def writeOffset : Nat := 32
def writeNext : Nat := 39
def writeDest (s : Cpu) : Val := s.regs.get .r14
def writtenValue : Val := 0

theorem write_checked (fast : Bool) :
    checkFragment fast (writeOffset) (writeOp) = true := by
  cases fast <;> decide +kernel

open Crypto.ChaCha20.X86_64 (fromReg)

def updated (s : Cpu) : Cpu :=
  {s with rip := s.rip + (7#64), mem := s.mem.writeSize .q (writeDest s) (writtenValue)}

theorem write_effect (s : Cpu) (live : s.ms = none) :
    execute (writeOp) s = updated s := by
  have store (d : GPR) (v : Val) (n : Nat) :
      step ⟨.mov .q (.mem (fromReg d)) (.imm v),n⟩ s =
        {s with rip := s.rip + BitVec.ofNat 64 n, mem := s.mem.writeSize .q (s.regs.get d) v} := by
    simp [step,Cpu.stopped,live,
      Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,Cpu.readOperand,fromReg,
      Ea.addr,Ea.offset,Cpu.writeOperand,Cpu.writeMem,Cpu.setRip]
  exact store .r14 0 7

#print axioms write_checked
#print axioms write_effect

end Crypto.BlsFastVerify.X86_64.Wrapper
