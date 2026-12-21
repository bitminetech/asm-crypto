import Proofs.KzgVerifyCellKzgProofBatch.RISCVVerdictReturn
import Proofs.KzgVerifyCellKzgProofBatch.RISCVValidationPair

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput Path)
open Entrance.Rows (Counter)
open Crypto.RISCV64 (CPU)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.RISCV64 (Access)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

open Challenge.Delivery (SavedExit)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute frameSlotAddress savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (stackMemory locals)


open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.Poly1305.RISCV64 (observations)
def failure : Route → Prop
  | .commitmentError | .cellError | .proofs _ _ none => True
  | _ => False

structure Rejected (c : Context) (v : Input) (u s : CPU) : Prop where
  ref : reference v = (s.reg 10,none)
  pos : s.pc = c.base + BitVec.ofNat 64 (Blocks.offset .restore)
  top : s.reg 2 = (stack u).body
  image : Blocks.Installed c s


theorem Run.rejected {trace : Trace} {route : Route} (h : Run c l v u trace route s)
    (bad : failure route) : Rejected c v u s := by
  have build {n : BitVec 64} (ref : reference v = (n,none)) (code : s.reg 10 = n)
      (pos : s.pc = c.base + BitVec.ofNat 64 (Blocks.offset .restore))
      (top : s.reg 2 = (stack u).body) (image : Blocks.Installed c s) :
      Rejected c v u s := ⟨by rw [code,ref],pos,top,image⟩
  cases route with
  | returned => contradiction
  | commitmentError =>
    have e := h.commitment
    exact build e.ref e.code e.pc e.sp e.image
  | cellError =>
    have e := h.cell
    exact build e.ref e.code e.pc e.sp e.image
  | proofs p ys ps =>
    cases ps with
    | some => contradiction
    | none =>
      have e := h.proof
      exact build e.ref e.code e.pc e.sp e.image

structure Restore (u s : CPU) (c : Context) : Prop where
  save : SavedExit u s
  grant : Blocks.Allowed c .restore s

def returned (s : CPU) := execute (leave .cell) s
def returning (s : CPU) := observations (leave .cell) s

theorem Rejected.path (h : Rejected c v u s) (r : Restore u s c) :
    Path c s (returning s) (returned s) := by
  apply Blocks.step .restore h.pos h.image
  exact r.grant

theorem Rejected.trace (h : Rejected c v u s) (e : Rejected c v w t)
    (same : stack u = stack w) :
    returning s = returning t := by
  have pc := h.pos.trans e.pos.symm
  have eq := h.top.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans e.top.symm)
  have logs := ExitTrace.return_events _ _ pc eq
  rw [Blocks.log,Blocks.log] at logs
  exact logs

theorem returning_length (s : CPU) : (returning s).length = 15 := rfl

#print axioms Run.rejected
#print axioms Rejected.path
#print axioms Rejected.trace
#print axioms returning_length
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validation
