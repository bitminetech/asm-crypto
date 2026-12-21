import Proofs.KzgVerifyCellKzgProofBatch.ARMScalePower

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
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
    Arrays.Keep m (Calls.entered (call .pow) c.base m) := by
  simp (config := {decide := true}) [Calls.entered,Arrays.Keep,State.writeReg64,State.readReg64,
    State.setPC,RegFile.read,RegFile.write]

attribute [local irreducible] args tested

theorem Visit.resume (h : Visit c l v p y es u i s) (child : PowerRun r log) :
    (powered c s).pc = c.base + 1380#64 := by
  have ret := child.result.pc
  exact ret.trans h.fields.2.2.2.2

theorem Visit.saved (h : Visit c l v p y es u i s) (child : PowerRun r log) :
    Arrays.Keep s (powered c s) := by
  have ret := child.result
  have prior := h.ready.1
  refine prior.trans ((call_regs c (args (tested s))).trans ?_)
  exact ⟨ret.sp,ret.saved 2,ret.saved 3,ret.saved 4,ret.saved 5,
    ret.saved 6,ret.saved 7,ret.saved 8,ret.saved 9,
    ret.running.trans (prior.2.2.2.2.2.2.2.2.2.trans h.cursor.live).symm⟩

theorem Visit.counters (h : Visit c l v p y es u i s) (child : PowerRun r log) :
    (powered c s).readReg64 .x27 = BitVec.ofNat 64 i ∧ (powered c s).readReg64 .x28 = (Accumulator.temporary l v).base := by
  obtain ⟨_,_,_,_,_,_,pos,buf⟩ := h.ready
  have ret := child.result
  have saved (z : State) :
      let q := Calls.entered (call .pow) c.base z
      q.readReg64 .x27 = z.readReg64 .x27 ∧ q.readReg64 .x28 = z.readReg64 .x28 := by
    simp (config := {decide := true}) [Calls.entered,State.writeReg64,State.readReg64,State.setPC,RegFile.read,RegFile.write]
  have eq := saved (args (tested s))
  exact ⟨(ret.saved 10).trans (eq.1.trans pos),
    (ret.saved 11).trans (eq.2.trans buf)⟩

#print axioms Visit.resume
#print axioms Visit.saved
#print axioms Visit.counters
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
