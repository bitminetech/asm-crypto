import Proofs.KzgVerifyBlobKzgProofBatch.ARMTransferSetup

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Crypto.Kzg.VerifyImpl.ARM64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.BlsFp12Conjugate (copyWords)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)


def front (c : Piece) (s : State) : Events :=
  decodedEvents (selectOps c) s

structure Start (ctx : Context) (c : Piece) (s : State) : Prop where
  profile : ctx.profile ∈ arm64ShaCalls
  pc : s.pc = ctx.base + BitVec.ofNat 64 (start c)
  image : (Calls.program ctx.profile ctx.base).CodeLoaded s.mem
  live : s.status = .Running

variable {ctx : Context} {c : Piece} {s t : State}

theorem Start.run (h : Start ctx c s) :
    Crypto.ARM64.Linked.LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s (front c s) (selected c s) := by
  obtain ⟨_,_,_,_,_,live⟩ := effect c s ctx.base h.pc
  exact PointArgs.sequence (selected_code c h.profile) h.pc h.image (live.trans h.live)

theorem Start.trace (h : Start ctx c s) (g : Start ctx c t)
    (stack : s.sp = t.sp) : front c s = front c t := by
  have pc := h.pc.trans g.pc.symm
  cases c <;> simp (config := {decide := true}) [front,selectOps,decodedEvents,
    instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,evalAddSub,
    State.writeReg,State.writeReg64,State.advancePC,pc,stack]

theorem front_length (c : Piece) (s : State) : (front c s).length ≤ 6 := by
  cases c
  · change 3 ≤ 6;decide
  · change 3 ≤ 6;decide
  · change 4 ≤ 6;decide
  · change 3 ≤ 6;decide
  · change 3 ≤ 6;decide

structure Site (ctx : Context) (c : Piece) (s : State) where
  first : Start ctx c s
  mid : State
  cpu : mid = selected c s
  copy : Accesses ctx c mid

theorem Site.state (h : Site ctx c s) :
    h.mid.readReg64 .x11 = origin ctx.base s c ∧ h.mid.readReg64 .x12 = destAddr s c ∧
    h.mid.sp = s.sp ∧ h.mid.mem = s.mem := by
  rw [h.cpu]
  obtain ⟨x,y,_,sp,m,_⟩ := effect c s ctx.base h.first.pc
  exact ⟨x,y,sp,m⟩

def Site.out (h : Site ctx c s) := block (chunk c) h.mid
def Site.trace (h : Site ctx c s) := front c s ++ log c h.mid

theorem Site.same (h : Site ctx c s) (g : Site ctx c t) (stack : s.sp = t.sp)
    (a : origin ctx.base s c = origin ctx.base t c) (b : destAddr s c = destAddr t c) :
    h.trace = g.trace := by
  obtain ⟨l,r,sp,_⟩ := h.state
  obtain ⟨l',r',sp',_⟩ := g.state
  rw [trace,trace,h.first.trace g.first stack,h.copy.trace g.copy (sp.trans (stack.trans sp'.symm))
    (l.trans (a.trans l'.symm)) (r.trans (b.trans r'.symm))]

theorem Site.result (h : Site ctx c s) :
    h.out.pc = ctx.base + BitVec.ofNat 64 (stop c) ∧ h.out.sp = s.sp ∧
    h.out.mem = copyWords s.mem (destAddr s c) (origin ctx.base s c) (chunk c).words ∧
    h.trace.length ≤ 150 := by
  have done := h.copy.run.2
  obtain ⟨l,r,sp,m⟩ := h.state
  refine ⟨?_,done.stack.trans sp,?_,?_⟩
  · unfold out
    rw [done.pc,h.copy.pc,BitVec.add_assoc,← BitVec.ofNat_add,advance]
  · unfold out
    rw [done.mem,l,r,m]
  · rw [trace,List.length_append]
    exact Nat.add_le_add (front_length _ _) (length _ _)

#print axioms Start.run
#print axioms Start.trace
#print axioms front_length
#print axioms Site.state
#print axioms Site.same
#print axioms Site.result
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport
