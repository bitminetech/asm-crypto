import Proofs.BlsHashToG2Point.X86Code
import Proofs.BlsXmd.X86Record
import Proofs.KzgCellChallenge.X86Prefix
import Proofs.Poly1305.X86Emit

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000

namespace Crypto.BlsHashToG2Point.X86_64

open X86
open Crypto.Kzg.Challenge.X86_64 (lea_q store_imm_q store_reg_q)
open Crypto.Kzg.CellChallenge.X86_64 (loadQ load_effect)
open Crypto.BlsXmd.X86_64 (rd wr Rows record)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def header : List Instr := [
  ⟨.mov .q (.mem {base := some .rbx}) (.imm 256), 7⟩,
  ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.imm 280), 8⟩,
  loadQ .rax .rdi 16 4,
  ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩,
  ⟨.bin .add .q (.reg .rax) (.imm 696), 6⟩,
  ⟨.lea .q .rcx {base := some .rbx, disp := 1704}, 7⟩,
  ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩,
  ⟨.lea .q .r8 {base := some .rbx, disp := 8}, 4⟩]

theorem header_shape (adx : Bool) : ((code adx).drop 9).take 8 = header := by
  cases adx <;> decide +kernel

def headerState (s : Cpu) : Cpu :=
  let w := s.regs.get .rbx
  let m := (s.mem.writeSize .q w 256).writeSize .q (w+8) 280
  let a := m.readSize .q (s.regs.get .rdi + 16)
  let b := m.readSize .q (s.regs.get .rsi + 16)
  let n := a + b + 696
  {s with regs := ((s.regs.set .rax n).set .rcx (w+1704)).set .r8 (w+8)
          mem := m.writeSize .q (w+1704) n
          flags := Flags.add .q (a+b) 696 (Flags.add .q a b s.flags)
          rip := s.rip + 43}

def headerRows (s : Cpu) : Rows :=
  let w := s.regs.get .rbx
  [[wr w],[wr (w+8)],[rd (s.regs.get .rdi+16)],[rd (s.regs.get .rsi+16)],[],[],[wr (w+1704)],[]]

private theorem add_mem (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩ s =
      let b := s.mem.readSize .q (s.regs.get .rsi+16)
      {s with regs := s.regs.set .rax (s.regs.get .rax + b)
              flags := Flags.add .q (s.regs.get .rax) b s.flags
              rip := s.rip + 4} := by
  rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live rfl]
  simp [Cpu.readOperand,Cpu.readMem,Ea.addr,Ea.offset,Cpu.setFlags,Cpu.setReg,Cpu.setRip,
    Value.writeView_q,Crypto.Poly1305.addWord_add]

private theorem add_size (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rax) (.imm 696), 6⟩ s =
      {s with regs := s.regs.set .rax (s.regs.get .rax + 696)
              flags := Flags.add .q (s.regs.get .rax) 696 s.flags
              rip := s.rip + 6} := by
  rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live rfl]
  simp [Cpu.readOperand,Cpu.setFlags,Cpu.setReg,Cpu.setRip,Value.trunc_q,Value.writeView_q,
    Crypto.Poly1305.addWord_add]

theorem header_step (s : Cpu) (live : s.ms = none) : X86.run header s = headerState s := by
  simp only [header,X86.run,List.foldl_cons,List.foldl_nil]
  simp (disch := exact live) only [lea_q,store_imm_q,store_reg_q,load_effect,add_mem,add_size]
  simp (config := {decide := true}) [headerState,Regs.get_set_ne,BitVec.add_assoc]

theorem header_events (s : Cpu) (live : s.ms = none) :
    rangeEvents header s = record s.rip header (headerRows s) := by
  simp (disch := exact live) only [header,record,headerRows,rangeEvents,lea_q,store_imm_q,
    store_reg_q,load_effect,add_mem,add_size]
  simp (config := {decide := true}) [loadQ,wr,rd,localAccesses,dataAccesses,operandAccess,Ea.addr,
    Ea.offset,Regs.get_set_ne,Size.bytes,BitVec.add_assoc]

#print axioms header_shape
#print axioms header_step
#print axioms header_events

end Crypto.BlsHashToG2Point.X86_64
