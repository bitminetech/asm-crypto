import Proofs.BlsEthFastAggregateVerify.X86Code
import Proofs.BlsExpandMessageXmd.X86Gate

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000
namespace Crypto.BlsEthFastAggregateVerify.X86_64

open X86
open Crypto.BlsXmd.X86_64


def countOps : List Instr :=
  [⟨.bin .cmp .q (.mem {base := some .rdi, disp := 16#64}) (.imm 0),5⟩,⟨.jcc .e 29#64,2⟩]

theorem count_shape (adx : Bool) : ((code adx).drop 11).take 2 = countOps := by
  cases adx <;> decide +kernel

def itemCount (s : Cpu) := s.mem.readSize .q (s.regs.get .rdi + 16#64)
def inspected (s : Cpu) :=
  {s with flags := Flags.sub .q (itemCount s) 0 s.flags,
          rip := s.rip + if itemCount s = 0 then 36#64 else 7#64}

theorem count_effect (s : Cpu) (live : s.ms = none) (can : canonical (s.rip + 36#64) = true) :
    X86.run countOps s = inspected s := by
  simp (config := {decide := true}) [X86.run,countOps,inspected,itemCount,X86.step,Cpu.stopped,live,
    wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,Op.lockIllegal,Cpu.setFlags,
    Cpu.setRipChecked,Cpu.getReg,Ea.addr,Ea.offset,Cpu.readMem,Value.trunc_q,BitVec.add_assoc,can,
    Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero]
  split <;> rfl

open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def countLog (s : Cpu) :=
  record s.rip countOps [[rd (s.regs.get .rdi+16#64)],[]]

theorem count_events (s : Cpu) (live : s.ms = none) :
    rangeEvents countOps s = countLog s := by
  simp (config := {decide := true}) [countOps,countLog,rangeEvents,record,rd,localAccesses,dataAccesses,
    operandAccess,Ea.addr,Ea.offset,Size.bytes,X86.step,Cpu.stopped,live,Cpu.setRip,Cpu.setFlags]

#print axioms count_shape
#print axioms count_effect
#print axioms count_events

end Crypto.BlsEthFastAggregateVerify.X86_64
