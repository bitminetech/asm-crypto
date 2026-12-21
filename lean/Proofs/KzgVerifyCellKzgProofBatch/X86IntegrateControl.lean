import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateOps

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate.Control

open X86
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk rd record)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg below)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

open Rows (cmp inc addr index count increased)

private theorem compared (s : Cpu) (live : s.ms = none) :
    X86.step cmp s = {s with flags := Flags.sub .q (s.regs.get .rax) (count s) s.flags, rip := s.rip + 5#64} := by
  simp (config := {decide := true}) [Rows.cmp,X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip,count,fromReg,Ea.addr,Ea.offset,BitVec.add_comm]

private theorem ae (a b : Val) (f : Flags) :
    Cc.ae.eval (Flags.sub .q a b f) = !decide (a.toNat < b.toNat) :=
  congrArg Bool.not (below a b f)

theorem branch (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 223#64) = true) :
    execute (code .test) s =
      {s with regs := s.regs.set .rax (index s)
              flags := Flags.sub .q (index s) (count s) s.flags
              rip := s.rip + if (index s).toNat < (count s).toNat
                then 16#64 else 223#64} := by
  have next : BitVec.ofNat 64 5 + (BitVec.ofNat 64 5 + BitVec.ofNat 64 (6)) = 16#64 := by
    rfl
  simp only [code,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,compared _ (by exact live),
    step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc]; exact target)]
  simp only [ae,BitVec.add_assoc]
  simp only [next]
  simp (config := {decide := true}) [index,addr,count,Regs.get_set_ne]
  split <;> rename_i h
  · rw [if_neg (Nat.not_lt.mpr h)]
  · rw [if_pos (Nat.lt_of_not_le h)]

theorem advance (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-212#64)) = true) :
    execute (code .back) s = {X86.step inc s with rip := s.rip + (-212#64)} := by
  have dest : 6#64 + (BitVec.ofNat 64 (5) +
      ((-223#64))) = (-212#64) := by
    rfl
  simp only [code,execute,List.foldl_cons,List.foldl_nil]
  rw [increased s live, step_jmp_rel _ (by exact live) (by simp only [BitVec.add_assoc,dest]; exact target)]
  simp only [BitVec.add_assoc,dest]

theorem events (s : Cpu) (live : s.ms = none) :
    rangeEvents (code .test) s = record s.rip (code .test) [[rd (addr s)],[rd (s.regs.get .rsp + 112)],[]] ∧
    rangeEvents (code .back) s = record s.rip (code .back) [[rd (addr s),⟨true,addr s,8⟩],[]] := by
  simp (config := {decide := true}) [code,Rows.inc,Rows.cmp,addr,loadWord,record,rangeEvents,rd,localAccesses,
    dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes,fromReg,X86.step,Cpu.stopped,live,
    Cpu.setRip,Cpu.setFlags,Cpu.writeOperand,Cpu.setReg,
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
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate.Control
