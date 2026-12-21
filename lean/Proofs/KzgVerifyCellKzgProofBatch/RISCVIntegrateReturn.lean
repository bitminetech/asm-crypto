import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateChild

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
variable {r : Request c s} {log : Events}

private theorem call_regs (c : Context) (m : CPU) :
    Arrays.Keep m (Calls.entered (call .interpolate) c.base m) := by
  simp (config := {decide := true}) [Calls.entered,Arrays.Keep,CPU.reg,CPU.put]

attribute [local irreducible] args tested

theorem Visit.resume (h : Visit c l v p y es u i s) (child : Run r log t) :
    t.pc = c.base + 910#64 :=
  child.returned.link.trans h.fields.2.2.2.2

theorem Visit.saved (h : Visit c l v p y es u i s) (child : Run r log t) :
    Arrays.Keep s t := by
  have ret := child.returned
  have prior := h.ready.1
  refine prior.trans ((call_regs c (args (tested s))).trans ?_)
  exact ⟨ret.stack,ret.saved 2,ret.saved 3,ret.saved 4,ret.saved 5,
    ret.saved 6,ret.saved 7,ret.saved 8,ret.saved 9⟩

theorem Visit.counters (h : Visit c l v p y es u i s) (child : Run r log t) :
    t.reg 25 = BitVec.ofNat 64 i ∧ t.reg 26 = (Accumulator.area l v).base := by
  obtain ⟨_,_,_,_,_,_,pos,buf⟩ := h.ready
  have ret := child.returned
  have saved (z : CPU) :
      let q := Calls.entered (call .interpolate) c.base z
      q.reg 25 = z.reg 25 ∧ q.reg 26 = z.reg 26 := by
    simp (config := {decide := true}) [Calls.entered,CPU.reg,CPU.put]
  have eq := saved (args (tested s))
  exact ⟨(ret.saved 10).trans (eq.1.trans pos),
    (ret.saved 11).trans (eq.2.trans buf)⟩

#print axioms Visit.resume
#print axioms Visit.saved
#print axioms Visit.counters
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
