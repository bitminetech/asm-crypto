import Proofs.KzgVerifyBlobKzgProofBatch.X86CopyTrace

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Copy.Setup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.Kzg.CellChallenge.X86_64 (countLoad count_load eventsFor observes)
open Crypto.Kzg.BatchImages.X86_64 (record rd)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open PointArgs (index sp src)
open Calculate (add_step)
open private mul_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

def offset (proof : Bool) : Nat := if proof then 622 else 547
def size (proof : Bool) : Nat := if proof then 28 else 17
def ops (proof : Bool) : List Instr :=
  (if proof then [loadWord .rax .rsp 80 5] else []) ++
  [⟨.imulr .q .rsi (.reg .rax) (some 48),4⟩,
   if proof then ⟨.bin .add .q (.reg .rsi) (.mem (fromReg .rsp 72)),5⟩
     else ⟨.bin .add .q (.reg .rsi) (.reg .r12),3⟩,
   loadWord .rdi .rsp 88 5] ++
   (if proof then [⟨.bin .add .q (.reg .rdi) (.imm 112),4⟩] else []) ++ [countLoad 48]

theorem linked (proof adx : Bool) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx p) (offset proof) (ops proof) = true := by
  have all : (Calls.profiles adx).all (fun q =>
      Block.checkSequence (Calls.bytes adx q) (offset proof) (ops proof)) = true := by
    cases adx <;> cases proof <;> decide +kernel
  exact List.all_eq_true.mp all p profile

theorem effect (proof : Bool) (s : Cpu) (live : s.ms = none) :
    let u := execute (ops proof) s
    u.regs.get .rsi = index proof s * 48#64 + src proof s ∧
    u.regs.get .rdi = s.mem.readSize .q (sp s + 88#64) + (if proof then 112#64 else 0#64) ∧
    u.regs.get .rcx = 48#64 ∧ u.rip = s.rip + BitVec.ofNat 64 (size proof) ∧
    sp u = sp s ∧ u.mem = s.mem ∧ u.ms = none := by
  cases proof <;> simp only [ops,src,index,size,sp,execute,Bool.false_eq_true,if_true,if_false,
    List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
  case' true => rw [load_word_effect _ _ _ _ _ live]
  all_goals rw [mul_step _ .rsi _ _ (by exact live),add_step _ .rsi _ _ (by exact live) rfl,
    load_word_effect _ _ _ _ _ (by exact live)]
  case' true => rw [add_step _ .rdi _ _ (by exact live) rfl]
  all_goals rw [count_load _ _ (by exact live)]
  all_goals simp (config := {decide := true}) [Cpu.readOperand,Cpu.getReg,Cpu.readMem,fromReg,Ea.addr,
    Ea.offset,Regs.get_set_ne,BitVec.add_assoc,live]

def log (proof : Bool) (s : Cpu) := record s.rip (ops proof)
  (if proof then [[rd (sp s+80)],[],[rd (sp s+72)],[rd (sp s+88)],[],[]]
   else [[],[],[rd (sp s+88)],[]])

theorem events (proof : Bool) (s : Cpu) (live : s.ms = none) :
    eventsFor (ops proof) s = log proof s := by
  cases proof <;> simp only [log,record,ops,sp,Bool.false_eq_true,if_false,if_true,
    List.cons_append,List.nil_append,eventsFor]
  all_goals simp (disch := first | exact live | decide) only [load_word_effect,add_step,step_imulr]
  all_goals simp (config := {decide := true}) [observes,localAccesses,dataAccesses,rd,loadWord,
    countLoad,operandAccess,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,BitVec.add_assoc]

theorem same_trace (proof : Bool) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (stack : sp s = sp t) :
    eventsFor (ops proof) s = eventsFor (ops proof) t := by
  rw [events _ s ls,events _ t lt]
  simp only [log,stack,pc]

#print axioms linked
#print axioms effect
#print axioms events
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Copy.Setup
