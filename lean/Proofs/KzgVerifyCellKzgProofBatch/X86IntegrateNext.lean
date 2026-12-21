import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateStore

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate

open X86
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk rd record)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg below)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

open Crypto.Kzg.CellChallenge.X86_64 (storeQ store_effect)

def inc : Instr := ⟨.bin .add .q (.reg .rax) (.imm 1),4⟩

private theorem increased (s : Cpu) (live : s.ms = none) :
    X86.step inc s = {s with regs := s.regs.set .rax (s.regs.get .rax + 1)
                             flags := Flags.add .q (s.regs.get .rax) 1 s.flags
                             rip := s.rip + 4#64} := by
  simp (config := {decide := true}) [inc,X86.step,Cpu.stopped,live,Cpu.readOperand,
    Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.writeOperand,Cpu.setReg,Value.writeView_q,Flags.addResult]

def advance (s : Cpu) := execute (code .next) s

theorem advance_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-119#64)) = true) :
    let t := advance s
    Arrays.Keep s t ∧ t.mem = s.mem.writeSize .q (s.regs.get .rsp + 96#64) (s.mem.readSize .q (s.regs.get .rsp + 96#64) + 1) ∧
    t.mem.readSize .q (t.regs.get .rsp + 96#64) = s.mem.readSize .q (s.regs.get .rsp + 96#64) + 1 ∧
    t.rip = s.rip + (if (s.mem.readSize .q (s.regs.get .rsp + 96#64) + 1).toNat < 64 then (-119#64) else 24#64) := by
  have ops : code .next = [loadWord .rax .rsp 96 5,inc,storeQ .rsp .rax 96 5,
    ⟨.bin .cmp .q (.reg .rax) (.imm 64),4⟩,⟨.jcc .b (-143#64),6⟩] := rfl
  simp only [advance,ops,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,increased _ (by exact live),
    store_effect _ _ _ _ _ (by exact live),step_cmp_reg_imm _ _ _ (by exact live),
    step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp (config := {decide := true}) [Arrays.Keep,Regs.get_set_ne,Cpu.getReg,Value.trunc_q,Value.uval,Crypto.X86_64.read64_write64,
    BitVec.add_assoc]
  split <;> simp_all

theorem advance_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Native.eventsFor (code .next) s = Native.eventsFor (code .next) t := by
  change rangeEvents (code .next) s = rangeEvents (code .next) t
  simp (config := {decide := true}) [code,rangeEvents,localAccesses,dataAccesses,
    operandAccess,Ea.addr,Ea.offset,Size.bytes,fromReg,X86.step,Cpu.stopped,ls,lt,storeQ,loadWord,
    Cpu.setRip,Cpu.setFlags,Cpu.writeOperand,Cpu.setReg,Cpu.writeMem,Regs.get_set_ne,pc,sp]

#print axioms advance_effect
#print axioms advance_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
