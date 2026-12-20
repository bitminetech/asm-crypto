import Proofs.BlsFastAggregateVerifyCached.X86Gate

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86
open Crypto.BlsXmd.X86_64
open Crypto.ChaCha20.X86_64 (fromReg)

def choose : List Instr :=
  [⟨.mov .q (.reg .rbx) (.reg .rdi),3⟩,⟨.mov .q (.reg .r12) (.reg .rdx),3⟩,
   ⟨.lea .q .r13 (fromReg .r9 8),4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 288)) (.reg .rcx),8⟩,
   ⟨.mov .q (.mem (fromReg .rsp 296)) (.reg .r8),8⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 384)),8⟩,
   ⟨.mov .q (.mem (fromReg .rsp 304)) (.reg .rax),8⟩,
   ⟨.mov .q (.mem (fromReg .rax)) (.imm 0),7⟩,
   ⟨.mov .q (.reg .rax) (.mem (fromReg .rsi 16)),4⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .e 908,6⟩]

theorem choose_shape (fast : Bool) : ((code fast).drop 11).take 11 = choose := by
  cases fast <;> decide +kernel

def spills (s : Cpu) :=
  (s.mem.writeSize .q (s.regs.get .rsp+288) (s.regs.get .rcx)).writeSize .q
    (s.regs.get .rsp+296) (s.regs.get .r8)
def outputPtr (s : Cpu) := (spills s).readSize .q (s.regs.get .rsp+384)
def cleared (s : Cpu) :=
  ((spills s).writeSize .q (s.regs.get .rsp+304) (outputPtr s)).writeSize .q (outputPtr s) 0
def count (s : Cpu) := (cleared s).readSize .q (s.regs.get .rsi+16)
def chosen (s : Cpu) :=
  let a := (s.regs.set .rbx (s.regs.get .rdi)).set .r12 (s.regs.get .rdx)
  let b := (a.set .r13 (s.regs.get .r9+8)).set .rax (outputPtr s)
  {s with
    regs := b.set .rax (count s), mem := cleared s
    flags := Flags.logic .q (count s) s.oracle.draw.1 s.flags, oracle := s.oracle.draw.2,
    rip := if count s = 0 then s.rip + 970#64 else s.rip + 62#64}

private theorem test_end (s : Cpu) (live : s.ms = none) (valid : canonical (s.rip+917#64) = true) :
    step ⟨.jcc .e 908,6⟩ (step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s) =
      {s with
        flags := Flags.logic .q (s.regs.get .rax) s.oracle.draw.1 s.flags
        oracle := s.oracle.draw.2
        rip := if s.regs.get .rax = 0 then s.rip + 917#64 else s.rip + 9#64} := by
  rw [near_branch _ _ _ (by simp [step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.setRip,Cpu.undefBit,Cpu.setFlags])
    (by simpa [step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.setRip,BitVec.add_assoc] using valid)]
  simp [step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.getReg,Cpu.undefBit,Cpu.setFlags,Cpu.setRip,
    Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q,Oracle.draw,BitVec.add_assoc]

def beforeTest (s : Cpu) :=
  {chosen s with flags := s.flags, oracle := s.oracle, rip := s.rip + 53#64}


private theorem copy_reg (s : Cpu) (d r : GPR) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.reg r),3⟩ s =
      {s with regs := s.regs.set d (s.regs.get r),rip := s.rip+3#64} := by
  simp [step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.setRip,
    Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Value.writeView_q]

private theorem address_reg (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .r13 (fromReg .r9 8),4⟩ s =
      {s with regs := s.regs.set .r13 (s.regs.get .r9+8),rip := s.rip+4#64} := by
  simp [step,Cpu.stopped,live,fromReg,Ea.offset,Cpu.setReg,Cpu.setRip,Value.writeView_q]

private theorem saveQ (s : Cpu) (r : GPR) (off : Val) (live : s.ms = none) :
    step ⟨.mov .q (.mem (fromReg .rsp off)) (.reg r),8⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.get .rsp+off) (s.regs.get r),rip := s.rip+8#64} := by
  simp [step,Cpu.stopped,live,wellFormed2,Operand.isMem,Operand.locked,Cpu.readOperand,Cpu.setRip,
    Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,fromReg,Ea.addr,Ea.offset]

private theorem saveZero (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem (fromReg .rax)) (.imm 0),7⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.get .rax) 0,rip := s.rip+7#64} := by
  simp [step,Cpu.stopped,live,wellFormed2,Operand.isMem,Operand.locked,Cpu.readOperand,Cpu.setRip,
    Cpu.writeOperand,Cpu.writeMem,fromReg,Ea.addr,Ea.offset]

private theorem read_word (s : Cpu) (r : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem (fromReg r off)),len⟩ s =
      {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get r+off)),
              rip := s.rip + BitVec.ofNat 64 len} := readQ s .rax r off len live

private theorem prepare_count (s : Cpu) (live : s.ms = none) :
    X86.run (choose.take 9) s = beforeTest s := by
  simp (disch := exact live) only [choose,List.take_succ_cons,List.take_zero,X86.run,
    List.foldl_cons,List.foldl_nil,copy_reg,address_reg,saveQ,saveZero,read_word]
  simp (config := {decide := true}) only [beforeTest,chosen,spills,outputPtr,cleared,count,
    Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]
  rfl

theorem choose_effect (s : Cpu) (live : s.ms = none) (can : canonical (s.rip+970#64) = true) :
    X86.run choose s = chosen s := by
  change step ⟨.jcc .e 908,6⟩ (step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
    (X86.run (choose.take 9) s)) = _
  rw [prepare_count s live,test_end _ (by exact live)
    (by simpa only [beforeTest,BitVec.add_assoc] using can)]
  simp only [beforeTest,chosen,Regs.get_set_same,BitVec.add_assoc]
  rfl

open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def chooseRows (s : Cpu) :=
  [[],[],[],[wr (s.regs.get .rsp+288)],[wr (s.regs.get .rsp+296)],
   [rd (s.regs.get .rsp+384)],[wr (s.regs.get .rsp+304)],[wr (outputPtr s)],
   [rd (s.regs.get .rsi+16)],[],[]]

theorem choose_events (s : Cpu) (live : s.ms = none) :
    rangeEvents choose s = record s.rip choose (chooseRows s) := by
  simp (config := {decide := true}) [rangeEvents,localAccesses,dataAccesses,operandAccess,rd,wr,
    choose,chooseRows,record,fromReg,spills,outputPtr,step,Cpu.stopped,live,
    Cpu.readOperand,
    Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.readMem,Cpu.writeMem,Cpu.setRip,
    Cpu.undefBit,Cpu.setFlags,Ea.addr,Ea.offset,Value.writeView_q,Value.trunc_q,
    Regs.get_set_ne,Size.bytes,BitVec.add_assoc]

#print axioms choose_shape
#print axioms choose_effect
#print axioms choose_events

end Crypto.BlsFastAggregateVerifyCached.X86_64
