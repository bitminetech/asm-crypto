import Proofs.KzgVerifyBlobKzgProofBatch.X86Dispatch
import Proofs.KzgVerifyBlobKzgProofBatch.X86Loops
import Proofs.KzgFrMul.X86SignedLow
import Proofs.BlsG1Neg.X86CopyTrace

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 9000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk rd record)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.BlsG1Neg.X86_64 (observations)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.Kzg.FrMul.X86_64 (imul_low)
open Crypto.Keccak256 (byteLength)

def offset (proof : Bool) := if proof then 387 else 220
def ops (proof : Bool) : List Instr :=
  (if proof then [loadWord .rax .rsp 80 5] else []) ++
  [⟨.imulr .q .rdi (.reg .rax) (some 48),4⟩,
   if proof then ⟨.bin .add .q (.reg .rdi) (.mem (fromReg .rsp 72)),5⟩
     else ⟨.bin .add .q (.reg .rdi) (.reg .r12),3⟩,
   ⟨.imulr .q .rsi (.reg .rax) (some 144),7⟩,
   if proof then ⟨.bin .add .q (.reg .rsi) (.mem (fromReg .rsp 8)),5⟩
     else ⟨.bin .add .q (.reg .rsi) (.mem (fromReg .rsp 0)),4⟩]

def size (proof : Bool) := if proof then 26 else 18
def call (proof : Bool) : Call := (offset proof + size proof,"crypto_kzg_validate_g1",-7136)

def matchBytes (proof : Bool) (bytes : List (Array UInt8)) : Bool :=
  let i := if proof then 91 else 54
  decide (byteLength (bytes.take i) = offset proof ∧
    ((bytes.drop i).take (ops proof).length).mapM decodeChunk = some (ops proof))

theorem linked (proof adx : Bool) {p : Placement} (placed : p ∈ Calls.profiles adx) :
    matchBytes proof (Calls.bytes adx p) = true ∧ call proof ∈ Calls.calls adx := by
  have all : (Calls.profiles adx).all (fun q => matchBytes proof (Calls.bytes adx q)) = true := by
    cases adx <;> cases proof <;> decide +kernel
  exact ⟨List.all_eq_true.mp all _ placed,by cases adx <;> cases proof <;> decide +kernel⟩

def sp (s : Cpu) := s.regs.get .rsp
def index (proof : Bool) (s : Cpu) :=
  if proof then s.mem.readSize .q (sp s+80) else s.regs.get .rax
def src (proof : Bool) (s : Cpu) :=
  if proof then s.mem.readSize .q (sp s+72) else s.regs.get .r12
def dst (proof : Bool) (s : Cpu) :=
  s.mem.readSize .q (sp s + if proof then 8 else 0)

private theorem mul_step (s : Cpu) (d : GPR) (k : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.imulr .q d (.reg .rax) (some k),len⟩ s =
      let t := step ⟨.imulr .q d (.reg .rax) (some k),len⟩ s
      {s with regs := s.regs.set d (s.regs.get .rax * k), rip := s.rip + BitVec.ofNat 64 len, flags := t.flags, oracle := t.oracle} := by
  rw [step_imulr _ _ _ _ live rfl rfl]
  simp only [Cpu.readOperand,Cpu.getReg,Value.trunc_q,Value.writeView_q,imul_low,Bool.false_eq_true,if_false]

private theorem add_step (s : Cpu) (d : GPR) (x : Operand) (len : Nat) (live : s.ms = none)
    (ok : (Op.bin .add .q (.reg d) x).lockIllegal = false) :
    step ⟨.bin .add .q (.reg d) x,len⟩ s =
      let a := s.regs.get d
      let b := s.readOperand .q (s.rip + BitVec.ofNat 64 len) x
      {s with regs := s.regs.set d (a+b), rip := s.rip + BitVec.ofNat 64 len, flags := Flags.add .q a b s.flags} := by
  have shape : wellFormed2 (.reg d) x = true := rfl
  rw [step]
  simp only [Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false,shape,ok,
    Bool.not_true,Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,
    Cpu.setReg,Cpu.setFlags,Cpu.setRip,Flags.addResult,Value.trunc_q,Value.writeView_q]

theorem effect (proof : Bool) (s : Cpu) (live : s.ms = none) :
    let t := execute (ops proof) s
    t.regs.get .rdi = index proof s * 48#64 + src proof s ∧
    t.regs.get .rsi = index proof s * 144#64 + dst proof s ∧
    t.regs.get .r13 = s.regs.get .r13 ∧
    t.rip = s.rip + BitVec.ofNat 64 (size proof) ∧ sp t = sp s ∧ t.mem = s.mem ∧ t.ms = none := by
  cases proof <;> simp only [ops,src,dst,index,size,sp,execute,Bool.false_eq_true,if_true,if_false,
    List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
  case' true => rw [Crypto.Poly1305.X86_64.load_word_effect _ _ _ _ _ live]
  all_goals
    rw [mul_step _ .rdi _ _ (by exact live),add_step _ .rdi _ _ (by exact live) rfl,
      mul_step _ .rsi _ _ (by exact live),add_step _ _ _ _ (by exact live) rfl]
    simp (config := {decide := true}) [Cpu.readOperand,Cpu.getReg,Cpu.readMem,fromReg,Ea.addr,
      Ea.offset,Regs.get_set_ne,BitVec.add_assoc,live]

def log (proof : Bool) (s : Cpu) := record s.rip (ops proof)
  (if proof then [[rd (sp s+80)],[],[rd (sp s+72)],[],[rd (sp s+8)]]
   else [[],[],[],[rd (sp s)]])

theorem events (proof : Bool) (s : Cpu) (live : s.ms = none) :
    observations (ops proof) s = log proof s := by
  cases proof <;> simp only [ops,log,sp,Bool.false_eq_true,if_true,if_false,List.cons_append,
    List.nil_append,observations,record]
  case' true => rw [Crypto.Poly1305.X86_64.load_word_effect _ _ _ _ _ live]
  all_goals
    rw [mul_step _ .rdi _ _ (by exact live),add_step _ .rdi _ _ (by exact live) rfl,
      mul_step _ .rsi _ _ (by exact live)]
    simp (config := {decide := true}) [rd,loadWord,Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses,localAccesses,dataAccesses,operandAccess,Ea.addr,
      Ea.offset,Size.bytes,fromReg,Regs.get_set_ne,BitVec.add_comm]

theorem same_trace (proof : Bool) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (stack : sp s = sp t) :
    observations (ops proof) s = observations (ops proof) t := by
  rw [events proof s ls,events proof t lt]
  simp only [log,pc,stack]

#print axioms linked
#print axioms effect
#print axioms events
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointArgs
