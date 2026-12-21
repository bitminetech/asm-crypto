import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeSerial
import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateEnter

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Events)
def target (c : Context) := CellRoutine.target (call .interpolate) c.base
def budget := Crypto.Kzg.Interpolate.ARM64.limit

structure Request (c : Context) (s : State) where
  child : Crypto.Kzg.Interpolate.ARM64.FullCall (target c)
  cpu : child.cpu = entered c s
  fpcr : BitVec 32

def Request.env (r : Request c s) : Crypto.Kzg.Interpolate.ARM64.Context r.child :=
  ⟨Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs.stationary _,r.fpcr⟩

variable {r : Request c s} {log : Events}

structure Run (r : Request c s) (log : Events) (t : State) : Prop where
  native : Crypto.Kzg.Interpolate.ARM64.Native r.child r.env log t
  bound : log.length ≤ budget

theorem Run.returned (h : Run r log t) :
    Crypto.Kzg.Interpolate.ARM64.Returned (target c) (entered c s) t := by
  rw [← r.cpu]
  exact h.native.returned

attribute [local irreducible] entered

theorem Visit.shared (h : Visit c l v p y es u i s) (g : Visit c l v p y es w i t)
    (same : stack u = stack w) (one : Request c s) (two : Request c t) :
    Crypto.Kzg.Interpolate.ARM64.PublicCall one.child.toCall two.child.toCall := by
  obtain ⟨d,a,b,sp,link⟩ := h.fields
  obtain ⟨e,f,z,sq,ret⟩ := g.fields
  constructor <;> simp only [one.cpu,two.cpu]
  · rw [sp,sq,same]
  · exact b.trans z.symm
  · exact a.trans f.symm
  · exact d.trans e.symm
  · exact link.trans ret.symm

theorem Visit.child_pair (h : Visit c l v p y es u i s) (g : Visit c l v p y es w i t)
    (same : stack u = stack w) (one : Request c s) (two : Request c t) :
    ∃ log m n, Run one log m ∧ Run two log n := by
  obtain ⟨log,m,n,left,right,bound⟩ := Crypto.Kzg.Interpolate.ARM64.bounded_pair
    (a := one.child) (b := two.child) one.env two.env (h.shared g same one two)
  exact ⟨log,m,n,⟨left,bound⟩,⟨right,bound⟩⟩

#print axioms Run.returned
#print axioms Visit.shared
#print axioms Visit.child_pair
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
