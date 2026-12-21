import Proofs.KzgVerifyCellKzgProofBatch.X86VerdictReturn
import Proofs.KzgVerifyCellKzgProofBatch.X86ValidationPair

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput)
open Entrance.Rows (Counter Path)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

open Challenge.Delivery (SavedExit)
open X86 (canonical)
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (stackMemory locals)


open Crypto.Kzg.BatchImages.X86_64 (leave leave_effect)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
def failure : Route → Prop
  | .commitmentError | .cellError | .proofs _ _ none => True
  | _ => False

structure Rejected (c : Context) (v : Input) (u s : Cpu) : Prop where
  ref : reference v = (s.regs.get .rax,none)
  pos : s.rip = c.base + BitVec.ofNat 64 (Blocks.offset .restore)
  top : s.regs.get .rsp = (stack u).body
  image : Blocks.Installed c s
  live : s.ms = none

theorem Run.rejected {trace : Trace} {route : Route} (h : Run c l v u trace route s)
    (bad : failure route) : Rejected c v u s := by
  have build {n : BitVec 64} (ref : reference v = (n,none)) (code : s.regs.get .rax = n)
      (pos : s.rip = c.base + BitVec.ofNat 64 (Blocks.offset .restore))
      (top : s.regs.get .rsp = (stack u).body) (image : Blocks.Installed c s) (live : s.ms = none) :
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

structure Restore (u s : Cpu) (c : Context) : Prop where
  save : SavedExit u s
  grant : Blocks.Allowed c .restore s

def returned (s : Cpu) := execute (leave .cell) s
def returning (s : Cpu) := rangeEvents (leave .cell) s

theorem Rejected.path (h : Rejected c v u s) (r : Restore u s c) :
    Blocks.Path c s (returning s) (returned s) := by
  apply Blocks.step .restore h.pos h.image
  exact r.grant

theorem Rejected.trace (h : Rejected c v u s) (e : Rejected c v w t)
    (same : stack u = stack w) :
    returning s = returning t := by
  have pc := h.pos.trans e.pos.symm
  have eq := h.top.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans e.top.symm)
  rw [returning,returning,ExitTrace.return_events _ h.live,ExitTrace.return_events _ e.live,pc,eq]

theorem returning_length (s : Cpu) : (returning s).length = 8 := rfl

#print axioms Run.rejected
#print axioms Rejected.path
#print axioms Rejected.trace
#print axioms returning_length
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
