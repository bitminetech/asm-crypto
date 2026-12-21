import Proofs.KzgVerifyCellKzgProofBatch.ARMValidationExit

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
structure NoValue (v : Input) (u s : State) : Prop where
  ref : reference v = (s.readReg64 .x0,none)
  live : s.status = .Running
  top : s.sp = u.sp
  ret : s.pc = (frameMem u 96).read64 (u.sp - 96#64 + 8#64)
  saved : ∀ i : Fin 12, s.readReg64 (savedRegister i.val) = (frameMem u 96).read64 (u.sp - 96#64 + BitVec.ofNat 64 (8 * i.val))

theorem Rejected.publish (h : Rejected c v u s) (r : Restore u s) :
    NoValue v u (returned s) ∧ (returned s).mem = s.mem := by
  obtain ⟨val,live,top,ret,mem,saved⟩ := leave_effect .cell s r.read.1 r.read.2
  refine ⟨⟨?_,live.trans h.live,top.trans ?_,ret.trans ?_,?_⟩,mem⟩
  · rw [returned,val,h.ref]
  · rw [h.slot]
    bv_omega
  · rw [h.slot,r.save.link]
  · intro i
    refine (saved i).trans ?_
    rw [h.slot,r.save.slots]

#print axioms Rejected.publish
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
