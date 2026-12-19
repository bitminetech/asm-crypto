import Proofs.BlsCoreVerifyPoint.X86Subgroup

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.X86_64.Wrapper

open Crypto.BlsCoreVerifyPoint.Image
open Crypto.Baseline (Address)
open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_observations_length)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)


def writeOp (header : Bool) : List Instr := if header then pairArgs.take 1 else clear
def writeOffset (header : Bool) : Nat := if header then 645 else 29
def writeNext (header : Bool) : Nat := if header then 653 else 36
def writeDest (header : Bool) (s : Cpu) : Val := if header then s.regs.get .r13 else s.regs.get .r14
def writtenValue (header : Bool) : Val := if header then 2 else 0

theorem write_checked (fast : Bool) (header : Bool) :
    checkFragment fast (writeOffset header) (writeOp header) = true := by
  cases fast <;> cases header <;> decide +kernel

open Crypto.ChaCha20.X86_64 (fromReg)

def updated (header : Bool) (s : Cpu) : Cpu :=
  {s with rip := s.rip + (if header then 8#64 else 7#64), mem := s.mem.writeSize .q (writeDest header s) (writtenValue header)}

theorem write_effect (header : Bool) (s : Cpu) (live : s.ms = none) :
    execute (writeOp header) s = updated header s := by
  have store (d : GPR) (v : Val) (n : Nat) :
      step ⟨.mov .q (.mem (fromReg d)) (.imm v),n⟩ s =
        {s with rip := s.rip + BitVec.ofNat 64 n, mem := s.mem.writeSize .q (s.regs.get d) v} := by
    simp [step,Cpu.stopped,live,
      Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,Cpu.readOperand,fromReg,
      Ea.addr,Ea.offset,Cpu.writeOperand,Cpu.writeMem,Cpu.setRip]
  cases header
  · exact store .r14 0 7
  · exact store .r13 2 8

#print axioms write_checked
#print axioms write_effect

end Crypto.BlsCoreVerifyPoint.X86_64.Wrapper
