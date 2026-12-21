import Proofs.KzgRecoverCellsAndKzgProofs.X86DescendOps

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Descending.Control

open X86
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk rd record)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg below)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

def addr (s : Cpu) := s.regs.get .rsp + 16#64
def index (s : Cpu) := s.mem.readSize .q (addr s)
def dec : Instr := ⟨.bin .sub .q (.mem (fromReg .rsp 16)) (.imm 1),6⟩

private theorem compared (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.bin .cmp .q (.mem (fromReg .rsp 16)) (.imm 0),6⟩ s =
      {s with flags := Flags.sub .q (index s) 0 s.flags, rip := s.rip + 6#64} := by
  simp (config := {decide := true}) [X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.readMem,
    Value.trunc_q,Cpu.setFlags,Cpu.setRip,index,addr,fromReg,Ea.addr,Ea.offset,BitVec.add_comm]

theorem branch (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 85#64) = true) :
    execute (code .test) s =
      {s with flags := Flags.sub .q (index s) 0 s.flags
              rip := s.rip + if index s = 0 then 85#64 else 8#64} := by
  simp only [code,execute,List.foldl_cons,List.foldl_nil,compared _ live]
  rw [step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  by_cases zero : index s = 0#64 <;>
    simp (config := {decide := true}) [Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,
      Value.isZero,Value.trunc_q,BitVec.add_assoc,zero]

theorem decreased (s : Cpu) (live : s.ms = none) :
    X86.step dec s = {s with mem := s.mem.writeSize .q (addr s) (index s - 1), flags := Flags.sub .q (index s) 1 s.flags, rip := s.rip + 6#64} := by
  simp (config := {decide := true}) [dec,addr,index,X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,fromReg,Ea.addr,Ea.offset,
    Value.trunc_q,Cpu.setFlags,Cpu.setRip,Flags.subResult,BitVec.add_comm]

theorem advance (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-77#64)) = true) :
    execute (code .back) s = {X86.step dec s with rip := s.rip + (-77#64)} := by
  have dest : 6#64 + (BitVec.ofNat 64 (2) +
      ((-85#64))) = (-77#64) := by
    rfl
  simp only [code,execute,List.foldl_cons,List.foldl_nil]
  change X86.step ⟨.jmp (.rel (-85#64)),2⟩ (X86.step dec s) = _
  rw [decreased s live, step_jmp_rel _ (by exact live) (by simp only [BitVec.add_assoc,dest]; exact target)]
  simp only [BitVec.add_assoc,dest]

theorem events (s : Cpu) (live : s.ms = none) :
    rangeEvents (code .test) s = record s.rip (code .test) [[rd (addr s)],[]] ∧
    rangeEvents (code .back) s = record s.rip (code .back) [[rd (addr s),⟨true,addr s,8⟩],[]] := by
  simp (config := {decide := true}) [code,addr,record,rangeEvents,rd,localAccesses,
    dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes,fromReg,X86.step,Cpu.stopped,live,
    Cpu.setRip,Cpu.setFlags,Cpu.writeOperand,
    Cpu.writeMem,BitVec.add_comm]

theorem same_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    rangeEvents (code .test) s = rangeEvents (code .test) t ∧
    rangeEvents (code .back) s = rangeEvents (code .back) t := by
  rw [(events s ls).1,(events t lt).1,(events s ls).2,(events t lt).2]
  simp [pc,addr,sp]

#print axioms branch
#print axioms advance
#print axioms same_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Descending.Control
