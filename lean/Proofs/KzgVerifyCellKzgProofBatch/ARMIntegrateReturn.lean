import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateChild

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
variable {r : Request c s} {log : Events}

private theorem call_regs (c : Context) (m : State) :
    Arrays.Keep m (Calls.entered (call .interpolate) c.base m) := by
  simp (config := {decide := true}) [Calls.entered,Arrays.Keep,State.writeReg64,State.readReg64,
    State.setPC,RegFile.read,RegFile.write]

attribute [local irreducible] args tested

theorem Visit.resume (h : Visit c l v p y es u i s) (child : Run r log t) :
    t.pc = c.base + 1164#64 :=
  child.returned.returns.trans h.fields.2.2.2.2

theorem Visit.saved (h : Visit c l v p y es u i s) (child : Run r log t) :
    Arrays.Keep s t := by
  have ret := child.returned
  have prior := h.ready.1
  refine prior.trans ((call_regs c (args (tested s))).trans ?_)
  have nv := ret.abi.nonvolatile
  exact ⟨ret.abi.stack,congrFun nv 1,congrFun nv 2,congrFun nv 3,congrFun nv 4,
    congrFun nv 5,congrFun nv 6,congrFun nv 7,congrFun nv 8,
    ret.live.trans (prior.2.2.2.2.2.2.2.2.2.trans h.cursor.live).symm⟩

theorem Visit.counters (h : Visit c l v p y es u i s) (child : Run r log t) :
    t.readReg64 .x27 = BitVec.ofNat 64 i ∧ t.readReg64 .x28 = (Accumulator.area l v).base := by
  obtain ⟨_,_,_,_,_,_,pos,buf⟩ := h.ready
  have ret := child.returned
  have saved (z : State) :
      let q := Calls.entered (call .interpolate) c.base z
      q.readReg64 .x27 = z.readReg64 .x27 ∧ q.readReg64 .x28 = z.readReg64 .x28 := by
    simp (config := {decide := true}) [Calls.entered,State.writeReg64,State.readReg64,State.setPC,RegFile.read,RegFile.write]
  have eq := saved (args (tested s))
  exact ⟨(congrFun ret.abi.nonvolatile 9).trans (eq.1.trans pos),
    (congrFun ret.abi.nonvolatile 10).trans (eq.2.trans buf)⟩

#print axioms Visit.resume
#print axioms Visit.saved
#print axioms Visit.counters
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
