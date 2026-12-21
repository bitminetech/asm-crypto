import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterState

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors.Control

open X86
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk rd record)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg below)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

def cmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rsp 24)),5⟩
def inc : Instr := ⟨.bin .add .q (.mem (fromReg .rsp 8)) (.imm 1),6⟩
def addr (s : Cpu) := s.regs.get .rsp + 8
def index (s : Cpu) := s.mem.readSize .q (addr s)
def count (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 24)

private theorem compared (s : Cpu) (live : s.ms = none) :
    X86.step cmp s = {s with flags := Flags.sub .q (s.regs.get .rax) (count s) s.flags, rip := s.rip + 5#64} := by
  simp (config := {decide := true}) [cmp,X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip,count,fromReg,Ea.addr,Ea.offset,BitVec.add_comm]

private theorem ae (a b : Val) (f : Flags) :
    Cc.ae.eval (Flags.sub .q a b f) = !decide (a.toNat < b.toNat) :=
  congrArg Bool.not (below a b f)

theorem branch (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 299#64) = true) :
    execute (code .test) s =
      {s with regs := s.regs.set .rax (index s)
              flags := Flags.sub .q (index s) (count s) s.flags
              rip := s.rip + if (index s).toNat < (count s).toNat
                then 16#64 else 299#64} := by
  have next : 5#64 + (5#64 + 6#64) = 16#64 := rfl
  change execute [loadWord .rax .rsp 8 5,cmp,⟨.jcc .ae 283,6⟩] s = _
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,compared _ (by exact live),
    step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc]; exact target)]
  simp only [ae,BitVec.add_assoc]
  simp only [next]
  simp (config := {decide := true}) [index,addr,count,Regs.get_set_ne]
  split <;> rename_i h
  · rw [if_neg (Nat.not_lt.mpr h)]
  · rw [if_pos (Nat.lt_of_not_le h)]

theorem increased (s : Cpu) (live : s.ms = none) :
    X86.step inc s = {s with mem := s.mem.writeSize .q (addr s) (index s + 1), flags := Flags.add .q (index s) 1 s.flags, rip := s.rip + 6#64} := by
  simp (config := {decide := true}) [inc,addr,index,X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,fromReg,Ea.addr,Ea.offset,
    Value.trunc_q,Cpu.setFlags,Cpu.setRip,Flags.addResult,BitVec.add_comm]

theorem advance (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-288#64)) = true) :
    execute (code .advance) s = {X86.step inc s with rip := s.rip + (-288#64)} := by
  have dest : 6#64 + (5#64 + (-299#64)) = -288#64 := rfl
  change execute [inc,⟨.jmp (.rel (-299#64)),5⟩] s = _
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [increased s live, step_jmp_rel _ (by exact live) (by simp only [BitVec.add_assoc,dest]; exact target)]
  simp only [BitVec.add_assoc,dest]

theorem events (s : Cpu) (live : s.ms = none) :
    rangeEvents (code .test) s = record s.rip (code .test) [[rd (addr s)],[rd (s.regs.get .rsp + 24)],[]] ∧
    rangeEvents (code .advance) s = record s.rip (code .advance) [[rd (addr s),⟨true,addr s,8⟩],[]] := by
  simp (config := {decide := true}) [code,addr,loadWord,record,rangeEvents,rd,localAccesses,
    dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes,fromReg,X86.step,Cpu.stopped,live,
    Cpu.setRip,Cpu.setFlags,Cpu.writeOperand,Cpu.setReg,
    Cpu.writeMem,BitVec.add_comm]

theorem same_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    rangeEvents (code .test) s = rangeEvents (code .test) t ∧
    rangeEvents (code .advance) s = rangeEvents (code .advance) t := by
  rw [(events s ls).1,(events t lt).1,(events s ls).2,(events t lt).2]
  simp [pc,addr,sp]

#print axioms branch
#print axioms advance
#print axioms same_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors.Control
