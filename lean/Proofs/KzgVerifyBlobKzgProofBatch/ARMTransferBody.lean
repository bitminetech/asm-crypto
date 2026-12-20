import Proofs.KzgVerifyBlobKzgProofBatch.ARMTransferCode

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

open Crypto.BlsG1Neg.ARM64 (WordGrants pairEventsSeries series_events)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def log (c : Piece) (s : State) := pairEventsSeries (chunk c).pairs s.pc s.sp
  (s.readReg64 .x11) (s.readReg64 .x12)

structure Accesses (ctx : Context) (c : Piece) (s : State) : Prop where
  profile : ctx.profile ∈ arm64ShaCalls
  pc : s.pc = ctx.base + BitVec.ofNat 64 (body c)
  image : (Calls.program ctx.profile ctx.base).CodeLoaded s.mem
  live : s.status = .Running
  rights : WordGrants s.mem (s.readReg64 .x11) (s.readReg64 .x12) (chunk c).words
  source : (⟨s.readReg64 .x11,8*(chunk c).words⟩ : Region).Valid
  target : (⟨s.readReg64 .x12,8*(chunk c).words⟩ : Region).Valid
  apart : (⟨s.readReg64 .x12,8*(chunk c).words⟩ : Region).Disjoint ⟨s.readReg64 .x11,8*(chunk c).words⟩

variable {ctx : Context} {c : Piece} {s t : State}

theorem Accesses.run (h : Accesses ctx c s) :
    Crypto.ARM64.Linked.LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s
      (log c s) (block (chunk c) s) ∧ Copied (chunk c) s (block (chunk c) s) := by
  have done := block_effect (chunk c) s h.rights h.source h.target h.apart
  have path := PointArgs.sequence (linked c h.profile) h.pc h.image (done.live.trans h.live)
  have observed : decodedEvents (chunk c).ops s = log c s := by
    rw [pairs_code]
    exact series_events _ _ (by rw [show 2*(chunk c).pairs = (chunk c).words by cases c <;> rfl];exact h.rights)
  rw [observed] at path
  exact ⟨path,done⟩

theorem Accesses.trace (h : Accesses ctx c s) (g : Accesses ctx c t) (stack : s.sp = t.sp)
    (src : s.readReg64 .x11 = t.readReg64 .x11) (dst : s.readReg64 .x12 = t.readReg64 .x12) :
    log c s = log c t := by rw [log,log,h.pc,g.pc,stack,src,dst]

theorem length (c : Piece) (s : State) : (log c s).length ≤ 144 := by
  have len (i : Nat) (pc sp src dst : BitVec 64) :
      (pairEventsSeries i pc sp src dst).length = 2 * i := by
    induction i generalizing pc src dst with
    | zero => rfl
    | succ i ih =>
      rw [pairEventsSeries,List.length_append,ih]
      change 2 + _ = _
      omega
  rw [log,len]
  cases c <;> decide

#print axioms Accesses.run
#print axioms Accesses.trace
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport
