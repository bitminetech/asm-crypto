import Proofs.KzgVerifyBlobKzgProofBatch.Loops
import Proofs.KzgVerifyBlobKzgProofBatch.X86Code
import Proofs.KzgBatchImages.X86Observations
import Proofs.ChaCha20.X86XorControl
import Proofs.Poly1305.X86MacFragments

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk rd record)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg below)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

def width : Loop → Nat
  | .transcript | .powers | .products => 2
  | _ => 6

def body (l : Loop) := BitVec.ofNat 64 (8 + width l)
def test (l : Loop) : List Instr :=
  [loadWord .rax .rsp 80 5,⟨.bin .cmp .q (.reg .rax) (.reg .r13),3⟩,
    ⟨.jcc .ae ((x86Site l).exitDelta - body l),width l⟩]

def inc : Instr := ⟨.bin .add .q (.mem (fromReg .rsp 80)) (.imm 1),6⟩
def jumpWidth (l : Loop) := match l with
  | .powers | .products => 2
  | _ => 5
def back (l : Loop) : List Instr :=
  [inc,⟨.jmp (.rel ((x86Site l).backDelta - BitVec.ofNat 64 (6 + jumpWidth l))),jumpWidth l⟩]

def matchesImage (code : List (Array UInt8)) (l : Loop) : Prop :=
  let a := x86Site l
  byteLength (code.take a.index) = a.offset ∧
  ((code.drop a.index).take 3).mapM decodeChunk = some (test l) ∧
  byteLength (code.take a.backIndex) = a.backOffset ∧
  ((code.drop a.backIndex).take 2).mapM decodeChunk = some (back l) ∧
  a.backOffset + 6 + jumpWidth l = a.stop

theorem linked (l : Loop) :
    matchesImage x86Instructions l ∧ matchesImage x86ADXInstructions l := by
  cases l <;> unfold matchesImage <;> decide +kernel

def addr (s : Cpu) := s.regs.get .rsp + 80
def index (s : Cpu) := s.mem.readSize .q (addr s)

private theorem ae (a b : Val) (f : Flags) :
    Cc.ae.eval (Flags.sub .q a b f) = !decide (a.toNat < b.toNat) :=
  congrArg Bool.not (below a b f)

theorem branch (l : Loop) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (x86Site l).exitDelta) = true) :
    execute (test l) s =
      {s with regs := s.regs.set .rax (index s)
              flags := Flags.sub .q (index s) (s.regs.get .r13) s.flags
              rip := s.rip + if (index s).toNat < (s.regs.get .r13).toNat
                then body l else (x86Site l).exitDelta} := by
  have dest : BitVec.ofNat 64 5 + (BitVec.ofNat 64 3 + (BitVec.ofNat 64 (width l) +
      ((x86Site l).exitDelta - body l))) = (x86Site l).exitDelta := by cases l <;> rfl
  have next : BitVec.ofNat 64 5 + (BitVec.ofNat 64 3 + BitVec.ofNat 64 (width l)) = body l := by
    cases l <;> rfl
  simp only [test,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,step_cmp_reg_reg _ _ _ (by exact live),
    step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc,dest]; exact target)]
  simp only [ae,BitVec.add_assoc,dest]
  simp only [next]
  simp (config := {decide := true}) [index,addr,Cpu.getReg,Value.trunc_q,Regs.get_set_ne]
  split <;> rename_i h
  · rw [if_neg (Nat.not_lt.mpr h)]
  · rw [if_pos (Nat.lt_of_not_le h)]

theorem increased (s : Cpu) (live : s.ms = none) :
    step inc s = {s with mem := s.mem.writeSize .q (addr s) (index s + 1)
                         flags := Flags.add .q (index s) 1 s.flags
                         rip := s.rip + 6#64} := by
  simp (config := {decide := true}) [inc,addr,index,step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,fromReg,Ea.addr,Ea.offset,
    Value.trunc_q,Cpu.setFlags,Cpu.setRip,Flags.addResult,BitVec.add_comm]

theorem advance (l : Loop) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (x86Site l).backDelta) = true) :
    execute (back l) s = {step inc s with rip := s.rip + (x86Site l).backDelta} := by
  have dest : 6#64 + (BitVec.ofNat 64 (jumpWidth l) +
      ((x86Site l).backDelta - BitVec.ofNat 64 (6 + jumpWidth l))) = (x86Site l).backDelta := by
    cases l <;> rfl
  simp only [back,execute,List.foldl_cons,List.foldl_nil]
  rw [increased s live, step_jmp_rel _ (by exact live) (by simp only [BitVec.add_assoc,dest]; exact target)]
  simp only [BitVec.add_assoc,dest]

theorem events (l : Loop) (s : Cpu) (live : s.ms = none) :
    rangeEvents (test l) s = record s.rip (test l) [[rd (addr s)],[],[]] ∧
    rangeEvents (back l) s = record s.rip (back l) [[rd (addr s),⟨true,addr s,8⟩],[]] := by
  simp (config := {decide := true}) [test,back,inc,addr,loadWord,record,rangeEvents,rd,localAccesses,
    dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes,fromReg,step,Cpu.stopped,live,
    Cpu.setRip,Cpu.setFlags,Cpu.writeOperand,Cpu.setReg,
    Cpu.writeMem,BitVec.add_comm]

theorem same_trace (l : Loop) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    rangeEvents (test l) s = rangeEvents (test l) t ∧
    rangeEvents (back l) s = rangeEvents (back l) t := by
  rw [(events l s ls).1,(events l t lt).1,(events l s ls).2,(events l t lt).2]
  simp [pc,addr,sp]

#print axioms linked
#print axioms branch
#print axioms increased
#print axioms advance
#print axioms events
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops
