import Proofs.KzgVerifyCellKzgProofBatch.X86ShiftOps

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift.Control

open X86
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk rd record)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg below)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

open Rows (count)

def cmp : Instr := ⟨.bin .cmp .q (.reg .rcx) (.mem (fromReg .rsp 112)),5⟩
def inc : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 1),4⟩

private theorem compared (s : Cpu) (live : s.ms = none) :
    X86.step cmp s = {s with flags := Flags.sub .q (s.regs.get .rcx) (count s) s.flags, rip := s.rip + 5#64} := by
  simp (config := {decide := true}) [cmp,X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip,count,fromReg,Ea.addr,Ea.offset,BitVec.add_comm]

private theorem ae (a b : Val) (f : Flags) :
    Cc.ae.eval (Flags.sub .q a b f) = !decide (a.toNat < b.toNat) :=
  congrArg Bool.not (below a b f)

theorem branch (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 66#64) = true) :
    execute (code .test) s =
      {s with flags := Flags.sub .q (s.regs.get .rcx) (count s) s.flags
              rip := s.rip + if (s.regs.get .rcx).toNat < (count s).toNat
                then 7#64 else 66#64} := by
  change execute [cmp,⟨.jcc .ae 59,2⟩] s = _
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [compared _ live,step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc]; exact target)]
  simp only [ae,BitVec.add_assoc]
  simp
  split <;> rename_i h
  · rw [if_neg (Nat.not_lt.mpr h)]
  · rw [if_pos (Nat.lt_of_not_le h)]

theorem increased (s : Cpu) (live : s.ms = none) :
    X86.step inc s = {s with regs := s.regs.set .rcx (s.regs.get .rcx + 1)
                             flags := Flags.add .q (s.regs.get .rcx) 1 s.flags
                             rip := s.rip + 4#64} := by
  simp (config := {decide := true}) [inc,X86.step,Cpu.stopped,live,Cpu.readOperand,
    Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.writeOperand,Cpu.setReg,Value.writeView_q,Flags.addResult]

theorem advance (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-60#64)) = true) :
    execute (code .back) s = {X86.step inc s with rip := s.rip + (-60#64)} := by
  change execute [inc,⟨.jmp (.rel (-66#64)),2⟩] s = _
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [increased s live,step_jmp_rel _ (by exact live) (by simp only [BitVec.add_assoc]; exact target)]
  simp only [BitVec.add_assoc]
  rfl

theorem same_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Native.eventsFor (code .test) s = Native.eventsFor (code .test) t ∧
    Native.eventsFor (code .back) s = Native.eventsFor (code .back) t := by
  change rangeEvents (code .test) s = rangeEvents (code .test) t ∧
    rangeEvents (code .back) s = rangeEvents (code .back) t
  simp (config := {decide := true}) [code,rangeEvents,localAccesses,dataAccesses,
    operandAccess,Ea.addr,Ea.offset,Size.bytes,fromReg,X86.step,Cpu.stopped,ls,lt,
    Cpu.setRip,Cpu.setFlags,Cpu.writeOperand,Cpu.setReg,pc,sp]

#print axioms branch
#print axioms increased
#print axioms advance
#print axioms same_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift.Control
