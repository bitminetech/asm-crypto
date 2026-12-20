import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcEnter
import Proofs.KzgVerifyBlobKzgProofBatch.RowHeader

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)

structure Start (eval : Bool) (l : Layout) (p : Placement) (base : BitVec 64) (s : State) : Prop where
  frame : Frame l s
  valid : l.row.Valid
  profile : p ∈ arm64ShaCalls
  pc : s.pc = base + BitVec.ofNat 64 (offset eval)
  code : (Calls.program p base).CodeLoaded s.mem
  live : s.status = .Running
  read : Granted eval s
  literal : Literal eval (middle eval s)
  write : s.mem.canWrite (arg2 s) 8 = true
  after : (Calls.program p base).CodeLoaded (s.mem.write64 (arg2 s) (capacity eval))

variable {eval : Bool} {l : Layout} {p : Placement} {base : BitVec 64} {s t : State}

def lastLog (eval : Bool) (p : Placement) (base : BitVec 64) (s : State) : List InstructionObservation :=
  [⟨s.pc+28#64,s.pc+32#64,s.sp,s.sp,[⟨true,arg2 s,8⟩]⟩] ++ Calls.callLog p (call eval) base s.sp

theorem Start.trace (h : Start eval l p base s) (g : Start eval l p base t)
    (stack : s.sp = t.sp) :
    decodedEvents (headOps eval) s = decodedEvents (headOps eval) t ∧
    event eval (middle eval s) = event eval (middle eval t) ∧
    lastLog eval p base s = lastLog eval p base t := by
  have pc := h.pc.trans g.pc.symm
  obtain ⟨_,_,_,_,ls,ss,_⟩ := effect eval s h.read
  obtain ⟨_,_,_,_,lt,st,_⟩ := effect eval t g.read
  refine ⟨same_trace _ _ _ h.read g.read pc stack,?_,?_⟩
  · unfold event middle
    rw [ls,lt,ss,st,pc,stack]
  · rw [lastLog,lastLog,h.frame.buffer,g.frame.buffer,pc,stack]

theorem Start.challenge (h : Start false l p base s) :
    let t := launch false p base s
    Path false p base s (decodedEvents (headOps false) s) (event false (middle false s))
      ([⟨s.pc+28#64,s.pc+32#64,s.sp,s.sp,[⟨true,arg2 s,8⟩]⟩] ++ Calls.callLog p (call false) base s.sp) t ∧
    t.pc = target p (call false) base ∧ t.readReg64 .lr = link 4 (call false) base ∧
    Hash.Args l (s.sp) t ∧
    t.sp = s.sp ∧ l.row.Header s.mem t.mem (capacity false) ∧ t.status = .Running := by
  obtain ⟨path,pos,lr,info,stack,mem,alive⟩ := Calculate.challenge base s h.profile h.pc h.code h.live h.read h.literal h.write h.after h.frame
  refine ⟨path,pos,lr,info,stack,?_,alive⟩
  rw [mem]
  exact BlobRow.header h.valid _ _

theorem Start.evaluate (h : Start true l p base s) :
    let t := launch true p base s
    Path true p base s (decodedEvents (headOps true) s) (event true (middle true s))
      ([⟨s.pc+28#64,s.pc+32#64,s.sp,s.sp,[⟨true,arg2 s,8⟩]⟩] ++ Calls.callLog p (call true) base s.sp) t ∧
    t.pc = target p (call true) base ∧ t.readReg64 .lr = link 4 (call true) base ∧
    Evaluate.ARM64.request t = l.row.evaluation ∧
    t.sp = s.sp ∧ l.row.Header s.mem t.mem (capacity true) ∧ t.status = .Running := by
  obtain ⟨path,pos,lr,info,stack,mem,alive⟩ := Calculate.evaluate base s h.profile h.pc h.code h.live h.read h.literal h.write h.after h.frame
  refine ⟨path,pos,lr,info,stack,?_,alive⟩
  rw [mem]
  exact BlobRow.header h.valid _ _

#print axioms Start.trace
#print axioms Start.challenge
#print axioms Start.evaluate
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
