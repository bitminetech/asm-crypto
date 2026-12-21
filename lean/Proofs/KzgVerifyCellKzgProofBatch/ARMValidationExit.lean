import Proofs.KzgVerifyCellKzgProofBatch.ARMVerdictReturn
import Proofs.KzgVerifyCellKzgProofBatch.ARMValidationPair

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput Path)
open Entrance.Rows (Counter)
open Arm64 (State)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256.ARM64 (frameMem)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

open Challenge.Delivery (SavedExit)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister)
open Crypto.Kzg.BatchImages.ARM64


open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
def failure : Route → Prop
  | .commitmentError | .cellError | .proofs _ _ none => True
  | _ => False

structure Rejected (c : Context) (v : Input) (u s : State) : Prop where
  ref : reference v = (s.readReg64 .x0,none)
  pos : s.pc = c.base + BitVec.ofNat 64 (Blocks.offset .restore)
  top : s.sp = (stack u).body
  image : Blocks.Installed c s
  live : s.status = .Running

theorem Run.rejected {trace : Trace} {route : Route} (h : Run c l v u trace route s)
    (bad : failure route) : Rejected c v u s := by
  have build {n : BitVec 64} (ref : reference v = (n,none)) (code : s.readReg64 .x0 = n)
      (pos : s.pc = c.base + BitVec.ofNat 64 (Blocks.offset .restore))
      (top : s.sp = (stack u).body) (image : Blocks.Installed c s) (live : s.status = .Running) :
      Rejected c v u s := ⟨by rw [code,ref],pos,top,image,live⟩
  cases route with
  | returned => contradiction
  | commitmentError =>
    have e := h.commitment
    exact build e.ref e.code e.pc e.sp e.image e.live
  | cellError =>
    have e := h.cell
    exact build e.ref e.code e.pc e.sp e.image e.live
  | proofs p ys ps =>
    cases ps with
    | some => contradiction
    | none =>
      have e := h.proof
      exact build e.ref e.code e.pc e.sp e.image e.live

structure Restore (u s : State) : Prop where
  save : SavedExit u s
  read : ExitTrace.Readable s

def returned (s : State) := runDecoded (leave .cell) s
def returning (s : State) := decodedEvents (leave .cell) s

theorem Rejected.path (h : Rejected c v u s) (r : Restore u s) :
    Path c s (returning s) (returned s) := by
  apply Blocks.step .restore h.pos h.image
  exact (leave_effect .cell s r.read.1 r.read.2).2.1.trans h.live

theorem Rejected.slot (h : Rejected c v u s) : frameBase .cell s = u.sp - 96#64 := by
  unfold frameBase
  rw [h.top]
  change u.sp - 240#64 + 144#64 = _
  bv_omega

theorem Rejected.trace (h : Rejected c v u s) (e : Rejected c v w t)
    (same : stack u = stack w)
    (r : Restore u s) (k : Restore w t)
    (ret : (frameMem u 96).read64 (u.sp - 96#64 + 8#64) =
      (frameMem w 96).read64 (w.sp - 96#64 + 8#64)) :
    returning s = returning t := by
  have pc := h.pos.trans e.pos.symm
  have eq := h.top.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans e.top.symm)
  have base : frameBase .cell s = frameBase .cell t := by simp only [frameBase,eq]
  have link : s.mem.read64 (frameBase .cell s + 8#64) = t.mem.read64 (frameBase .cell t + 8#64) := by
    rw [h.slot,e.slot,r.save.link,k.save.link,ret]
  rw [returning,returning,ExitTrace.return_events _ r.read,ExitTrace.return_events _ k.read,link,pc,eq,base]

theorem returning_length (s : State) : (returning s).length = 8 := rfl

#print axioms Run.rejected
#print axioms Rejected.path
#print axioms Rejected.slot
#print axioms Rejected.trace
#print axioms returning_length
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
