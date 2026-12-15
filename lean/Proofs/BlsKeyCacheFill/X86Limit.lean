import Proofs.BlsKeyCacheFill.X86Bounds
namespace Crypto.BlsKeyCacheFill.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect execute_append)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def lengthAt (s : Cpu) := s.mem.readSize .q (s.regs.get .rdx)
def total (s : Cpu) := s.regs.get .r13 + lengthAt s

def summed (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .r13 (total s), rip := s.rip + 3#64,
          flags := Flags.add .q (s.regs.get .r13) (lengthAt s) s.flags}

theorem add_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .r13) (.mem (fromReg .rdx 0)),3⟩ s = summed s := by
  have mask (x : Val) : x &&& Size.q.mask = x := by bv_kernel
  simp [mask,summed,total,lengthAt,fromReg,step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,
    Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,wellFormed2,Operand.isMem,
    Operand.locked,Ea.addr,Ea.offset,Cpu.readMem,Flags.addResult,Value.trunc]

def boundsCode (s : Cpu) := sumGate ++ if total s < s.regs.get .r13 then clipEnd else
  compareCount ++ if total s ≤ s.regs.get .rax then [] else clipEnd

structure Bounded (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 13#64
  regs : t.regs = s.regs.set .r13 (clipped (s.regs.get .r13) (lengthAt s) (s.regs.get .rax))
  live : t.ms = none
  memory : t.mem = s.mem

private theorem replaceR13 (r : Regs) (x y : Val) :
    (r.set .r13 x).set .r13 y = r.set .r13 y := by rfl

theorem bounds_effect (s : Cpu) (live : s.ms = none)
    (clip : canonical (s.rip + 10#64) = true)
    (loop : canonical (s.rip + 13#64) = true) :
    Bounded s (execute (boundsCode s) s) := by
  simp only [boundsCode,bounds_bytes.1,bounds_bytes.2.1,bounds_bytes.2.2.1,execute_append]
  have first : execute [⟨.bin .add .q (.reg .r13) (.mem (fromReg .rdx 0)),3⟩,⟨.jcc .b 5,2⟩] s =
      {(summed s) with rip := s.rip + if total s < s.regs.get .r13 then 10#64 else 5#64} := by
    simp only [execute,List.foldl_cons,List.foldl_nil,add_effect _ live]
    rw [step_jcc _ _ (by exact live) (fun _ => by
      change canonical (s.rip + 3#64 + 2#64 + 5#64) = true
      simpa only [BitVec.add_assoc] using clip)]
    simp only [summed,carry_add,decide_eq_true_eq,total,BitVec.add_assoc]
    split <;> rfl
  rw [first]
  by_cases carry : total s < s.regs.get .r13
  · simp only [if_pos carry,execute,List.foldl_cons,List.foldl_nil]
    rw [move_effect _ _ _ (by exact live)]
    constructor <;> simp (config := {decide := true}) [summed,Regs.get_set_ne,replaceR13,live,
      BitVec.add_assoc,clipped,show s.regs.get .r13 + lengthAt s < s.regs.get .r13 from carry]
  · simp only [if_neg carry,execute_append]
    simp only [execute,List.foldl_cons,List.foldl_nil]
    rw [cmp_effect _ _ _ (by exact live),step_jcc _ _ (by exact live) (fun _ => by
      change canonical (s.rip + 5#64 + 3#64 + 2#64 + 3#64) = true
      simpa only [BitVec.add_assoc] using loop)]
    simp (config := {decide := true}) only [summed,lower_same,Regs.get_set_same,Regs.get_set_ne,
      decide_eq_true_eq,BitVec.add_assoc]
    by_cases ok : total s ≤ s.regs.get .rax
    · simp only [if_pos ok,List.foldl_nil]
      exact ⟨rfl,by unfold clipped;unfold total at carry ok; rw [if_neg carry,if_pos ok];rfl,live,rfl⟩
    · simp only [if_neg ok,List.foldl_cons,List.foldl_nil]
      rw [move_effect _ _ _ (by exact live)]
      constructor <;> simp (config := {decide := true}) [Regs.get_set_ne,replaceR13,live,
        BitVec.add_assoc,clipped,show ¬s.regs.get .r13 + lengthAt s < s.regs.get .r13 from carry,
        show ¬s.regs.get .r13 + lengthAt s ≤ s.regs.get .rax from ok]
end Crypto.BlsKeyCacheFill.X86_64
