import Proofs.KzgVerifyCellKzgProofBatch.X86SearchIndex
import Proofs.ChaCha20.X86XorControl
import Proofs.KzgVerifyCellKzgProofBatch.X86ArrayStrides

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search.Block

open X86
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk rd record)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg below)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

def cmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rsp 88)),5⟩
def test := ops .test
def inc : Instr := ⟨.bin .add .q (.mem (fromReg .rsp 96)) (.imm 1),6⟩
def back := ops .advance

def addr (s : Cpu) := s.regs.get .rsp + 96
def index (s : Cpu) := s.mem.readSize .q (addr s)
def count (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 88)

private theorem compared (s : Cpu) (live : s.ms = none) :
    X86.step cmp s = {s with flags := Flags.sub .q (s.regs.get .rax) (count s) s.flags, rip := s.rip + 5#64} := by
  simp (config := {decide := true}) [cmp,X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip,count,fromReg,Ea.addr,Ea.offset,BitVec.add_comm]

private theorem ae (a b : Val) (f : Flags) :
    Cc.ae.eval (Flags.sub .q a b f) = !decide (a.toNat < b.toNat) :=
  congrArg Bool.not (below a b f)

theorem branch (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 150#64) = true) :
    execute (test) s =
      {s with regs := s.regs.set .rax (index s)
              flags := Flags.sub .q (index s) (count s) s.flags
              rip := s.rip + if (index s).toNat < (count s).toNat
                then 16#64 else 150#64} := by
  have dest : BitVec.ofNat 64 5 + (BitVec.ofNat 64 5 + (BitVec.ofNat 64 6 +
      (150#64 - 16#64))) = 150#64 := by rfl
  have next : BitVec.ofNat 64 5 + (BitVec.ofNat 64 5 + BitVec.ofNat 64 6) = 16#64 := by
    rfl
  change execute [loadWord .rax .rsp 96 5,cmp,⟨.jcc .ae (150#64 - 16#64),6⟩] s = _
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,compared _ (by exact live),
    step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc,dest]; exact target)]
  simp only [ae,BitVec.add_assoc,dest]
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
    (target : canonical (s.rip + (-139#64)) = true) :
    execute (back) s = {X86.step inc s with rip := s.rip + (-139#64)} := by
  have dest : 6#64 + (BitVec.ofNat 64 5 +
      ((-139#64) - BitVec.ofNat 64 (6 + 5))) = (-139#64) := by
    rfl
  change execute [inc,⟨.jmp (.rel ((-139#64) - BitVec.ofNat 64 (6 + 5))),5⟩] s = _
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [increased s live, step_jmp_rel _ (by exact live) (by simp only [BitVec.add_assoc,dest]; exact target)]
  simp only [BitVec.add_assoc,dest]

def cursor (s : Cpu) := s.regs.get .rax
def row (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 104#64)
def out (p : Part) (s : Cpu) := execute (ops p) s

theorem test_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 150#64) = true) :
    let t := out .test s
    t.rip = s.rip + (if (index s).toNat < (count s).toNat then 16#64 else 150#64) ∧
    Arrays.Keep s t ∧ t.mem = s.mem ∧ cursor t = index s ∧ second t = second s ∧ row t = row s := by
  have h : out .test s = _ := branch s live target
  rw [h]
  simp (config := {decide := true}) [row,cursor,second,Arrays.Keep,Regs.get_set_ne]

#print axioms test_effect
#print axioms advance
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search.Block
