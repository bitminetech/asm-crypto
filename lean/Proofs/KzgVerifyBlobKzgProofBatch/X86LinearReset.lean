import Proofs.KzgVerifyBlobKzgProofBatch.Weighted
import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open LinearArgs (ops offset call Layout launch written)
open Weights (Header Frame Inputs Output)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.G1Lincomb.X86_64 (Rom request instructionBound)

open Weights (phase After)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

def reset (_second : Bool) : List Instr := [⟨.mov .q (.mem (fromReg .rsp 80)) (.imm 0),9⟩]

def atReset (p : Bool) : Nat := if p then 1003 else 876
def atLoop (p : Bool) : Nat := if p then 1012 else 885
def resume (p : Bool) (s : Cpu) := execute (reset p) s
def resetLog (p : Bool) (s : Cpu) : Events := eventsFor (reset p) s

theorem linked (p adx : Bool) {q : Placement} (profile : q ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx q) (atReset p) (reset p) = true := by
  have all : (Calls.profiles adx).all (fun k => Block.checkSequence (Calls.bytes adx k) (atReset p) (reset p)) = true := by
    cases adx <;> cases p <;> decide +kernel
  exact List.all_eq_true.mp all _ profile

structure Continue (ctx : Context) (r : Region) (p : Bool) (s : Cpu) : Prop where
  profile : ctx.profile ∈ Calls.profiles ctx.adx
  image : Crypto.X86_64.FieldReplay.loaded (Calls.bytes ctx.adx ctx.profile) ctx.base s
  text : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes ctx.adx ctx.profile) ctx.base ctx.auth
  live : s.ms = none
  ready : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth s (reset p)
  valid : (⟨PointArgs.sp s + 80#64,8⟩ : Region).Valid
  free : (⟨PointArgs.sp s + 80#64,8⟩ : Region).Disjoint r

variable {ctx : Context} {p : Bool} {s t : Cpu} {r : Region} {v : Input} {a : Batch}

theorem entry_pc (ctx : Context) (p : Bool) :
    link ctx (phase p) = ctx.base + BitVec.ofNat 64 (atReset p) := by cases p <;> rfl

theorem effect (h : Continue ctx r p s) :
    let t := resume p s
    t.rip = s.rip + 9#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem.writeSize .q (s.regs.get .rsp+80#64) 0#64 := by
  simp (disch := exact h.live) [resume,reset,execute,fromReg,store_imm_q,h.live]

theorem Continue.run (h : Continue ctx r p s) (pc : s.rip = link ctx (phase p)) :
    Crypto.X86_64.Linked.LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s (resetLog p s) (resume p s) ∧
    (resume p s).rip = ctx.base + BitVec.ofNat 64 (atLoop p) ∧
    PointArgs.sp (resume p s) = PointArgs.sp s ∧
    ∀ q, r.Contains q → (byteView (resume p s).mem).cells q = (byteView s.mem).cells q := by
  rw [entry_pc] at pc
  obtain ⟨last,stack,memory⟩ := effect h
  refine ⟨?_,?_,stack,?_⟩
  · obtain ⟨_,path,_,obs⟩ := Block.replay_sequence (linked p ctx.adx h.profile) pc h.text h.image h.ready
    rw [obs] at path
    exact path
  · rw [last,pc,BitVec.add_assoc]
    cases p <;> rfl
  · intro q hit
    rw [memory,Crypto.X86_64.byteView_write64]
    exact BlsPairingCheck.outside_store _ _ h.valid q (fun bad => h.free q ⟨bad,hit⟩)

theorem reset_trace (p : Bool) (s t : Cpu) (pc : s.rip = t.rip)
    (stack : PointArgs.sp s = PointArgs.sp t) : resetLog p s = resetLog p t := by
  change s.regs.get .rsp = t.regs.get .rsp at stack
  simp [resetLog,reset,eventsFor,Crypto.Kzg.CellChallenge.X86_64.observes,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    Ea.addr,Ea.offset,fromReg,Size.bytes,pc,stack]

theorem reset_length (p : Bool) (s : Cpu) : (resetLog p s).length ≤ 4 := by
  change 1 ≤ 4;decide

#print axioms linked
#print axioms entry_pc
#print axioms effect
#print axioms Continue.run
#print axioms reset_trace
#print axioms reset_length
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearStage
