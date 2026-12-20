import Proofs.BlsFastAggregateVerifyCached.X86SeedPublic
import Proofs.BlsFastAggregateVerifyCached.X86SelectReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86 Crypto.Baseline
open Crypto.BlsXmd.X86_64 (record rd wr readQ addRR)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)

def cursorCode : List Instr :=
  [⟨.mov .q (.mem (fromReg .rsp 312)) (.reg .rax),8⟩,
   ⟨.mov .q (.reg .rbp) (.mem (fromReg .rsi 8)),4⟩,
   ⟨.bin .add .q (.reg .rbp) (.reg .rsi),3⟩]

theorem cursor_checked (fast : Bool) : checkFragment fast 98 cursorCode = true := by
  cases fast <;> decide +kernel

def saveRemaining (s : Cpu) := s.mem.writeSize .q (s.regs.get .rsp+312) (s.regs.get .rax)
def cursorOffset (s : Cpu) := (saveRemaining s).readSize .q (s.regs.get .rsi + 8)
def advanced (s : Cpu) : Cpu :=
  {s with
    regs := (s.regs.set .rbp (cursorOffset s)).set .rbp (cursorOffset s + s.regs.get .rsi)
    flags := Flags.add .q (cursorOffset s) (s.regs.get .rsi) s.flags
    mem := saveRemaining s
    rip := s.rip + 15#64}

private theorem save_remaining (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem (fromReg .rsp 312)) (.reg .rax),8⟩ s =
      {s with mem := saveRemaining s,rip := s.rip+8#64} := by
  simp [saveRemaining,step,Cpu.stopped,live,wellFormed2,Operand.isMem,Operand.locked,
    Cpu.readOperand,Cpu.setRip,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,fromReg,Ea.addr,Ea.offset]

theorem advance_effect (s : Cpu) (live : s.ms = none) : execute cursorCode s = advanced s := by
  simp (disch := exact live) only [cursorCode,execute,List.foldl_cons,List.foldl_nil,save_remaining]
  rw [show fromReg .rsi 8 = {base := some .rsi,disp := 8} from rfl,
    readQ _ _ _ _ _ (by exact live),addRR _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [advanced,cursorOffset,Regs.get_set_ne,BitVec.add_assoc]

def cursorRows (s : Cpu) :=
  [[wr (s.regs.get .rsp+312)],[rd (s.regs.get .rsi+8)],[]]

theorem cursor_events (s : Cpu) (live : s.ms = none) :
    rangeEvents cursorCode s = record s.rip cursorCode (cursorRows s) := by
  simp (config := {decide := true}) [rangeEvents,localAccesses,dataAccesses,operandAccess,rd,wr,
    cursorCode,cursorRows,record,fromReg,step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.readMem,Cpu.writeMem,Cpu.setRip,
    Ea.addr,Ea.offset,Value.writeView_q,Size.bytes,BitVec.add_assoc]

#print axioms cursor_checked
#print axioms advance_effect
#print axioms cursor_events

end Crypto.BlsFastAggregateVerifyCached.X86_64
