import Proofs.KzgVerifyCellKzgProofBatch.X86ArrayPath
import Proofs.KzgVerifyCellKzgProofBatch.Iterate
import Proofs.ChaCha20.X86XorControl

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows

open X86
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk rd record)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg below)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

def site : Rows → RowSite
  | .commitments => ⟨299,554,565⟩
  | .cells => ⟨574,623,631⟩
  | .proofs => ⟨640,685,693⟩

def width (l : Rows) := if l = .commitments then 6 else 2
def body (l : Rows) := BitVec.ofNat 64 (10 + width l)
def cmp : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rsp 112)),5⟩
def test (l : Rows) : List Instr :=
  [loadWord .rax .rsp 104 5,cmp,⟨.jcc .ae ((site l).exitDelta - body l),width l⟩]

def inc : Instr := ⟨.bin .add .q (.mem (fromReg .rsp 104)) (.imm 1),6⟩
def jumpWidth (l : Rows) := if l = .commitments then 5 else 2
def back (l : Rows) : List Instr :=
  [inc,⟨.jmp (.rel ((site l).backDelta - BitVec.ofNat 64 (6 + jumpWidth l))),jumpWidth l⟩]

def addr (s : Cpu) := s.regs.get .rsp + 104
def index (s : Cpu) := s.mem.readSize .q (addr s)
def count (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 112)

private theorem compared (s : Cpu) (live : s.ms = none) :
    X86.step cmp s = {s with flags := Flags.sub .q (s.regs.get .rax) (count s) s.flags, rip := s.rip + 5#64} := by
  simp (config := {decide := true}) [cmp,X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip,count,fromReg,Ea.addr,Ea.offset,BitVec.add_comm]

private theorem ae (a b : Val) (f : Flags) :
    Cc.ae.eval (Flags.sub .q a b f) = !decide (a.toNat < b.toNat) :=
  congrArg Bool.not (below a b f)

theorem branch (l : Rows) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (site l).exitDelta) = true) :
    execute (test l) s =
      {s with regs := s.regs.set .rax (index s)
              flags := Flags.sub .q (index s) (count s) s.flags
              rip := s.rip + if (index s).toNat < (count s).toNat
                then body l else (site l).exitDelta} := by
  have dest : BitVec.ofNat 64 5 + (BitVec.ofNat 64 5 + (BitVec.ofNat 64 (width l) +
      ((site l).exitDelta - body l))) = (site l).exitDelta := by cases l <;> rfl
  have next : BitVec.ofNat 64 5 + (BitVec.ofNat 64 5 + BitVec.ofNat 64 (width l)) = body l := by
    cases l <;> rfl
  simp only [test,execute,List.foldl_cons,List.foldl_nil]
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

theorem advance (l : Rows) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (site l).backDelta) = true) :
    execute (back l) s = {X86.step inc s with rip := s.rip + (site l).backDelta} := by
  have dest : 6#64 + (BitVec.ofNat 64 (jumpWidth l) +
      ((site l).backDelta - BitVec.ofNat 64 (6 + jumpWidth l))) = (site l).backDelta := by
    cases l <;> rfl
  simp only [back,execute,List.foldl_cons,List.foldl_nil]
  rw [increased s live, step_jmp_rel _ (by exact live) (by simp only [BitVec.add_assoc,dest]; exact target)]
  simp only [BitVec.add_assoc,dest]

theorem events (l : Rows) (s : Cpu) (live : s.ms = none) :
    rangeEvents (test l) s = record s.rip (test l) [[rd (addr s)],[rd (s.regs.get .rsp + 112)],[]] ∧
    rangeEvents (back l) s = record s.rip (back l) [[rd (addr s),⟨true,addr s,8⟩],[]] := by
  simp (config := {decide := true}) [test,back,inc,cmp,addr,loadWord,record,rangeEvents,rd,localAccesses,
    dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes,fromReg,X86.step,Cpu.stopped,live,
    Cpu.setRip,Cpu.setFlags,Cpu.writeOperand,Cpu.setReg,
    Cpu.writeMem,BitVec.add_comm]

theorem same_trace (l : Rows) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    rangeEvents (test l) s = rangeEvents (test l) t ∧
    rangeEvents (back l) s = rangeEvents (back l) t := by
  rw [(events l s ls).1,(events l t lt).1,(events l s ls).2,(events l t lt).2]
  simp [pc,addr,sp]

#print axioms branch
#print axioms advance
#print axioms same_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
