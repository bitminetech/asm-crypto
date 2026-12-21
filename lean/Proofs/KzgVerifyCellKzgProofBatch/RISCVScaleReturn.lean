import Proofs.KzgVerifyCellKzgProofBatch.RISCVScalePower

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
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
    Arrays.Keep m (Calls.entered (call .pow) c.base m) := by
  simp (config := {decide := true}) [Calls.entered,Arrays.Keep,CPU.reg,CPU.put]

attribute [local irreducible] args tested

theorem Visit.resume (h : Visit c l v p y es u i s) (child : PowerRun r log) :
    (powered c s).pc = c.base + 1084#64 := by
  have ret := child.result.pc
  rw [r.cpu] at ret
  exact ret.trans h.fields.2.2.2.2

theorem Visit.saved (h : Visit c l v p y es u i s) (child : PowerRun r log) :
    Arrays.Keep s (powered c s) := by
  have ret := child.result
  have savedRegs := ret.saved
  have stackEq := ret.stack
  rw [r.cpu] at savedRegs stackEq
  have prior := h.ready.1
  refine prior.trans ((call_regs c (args (tested s))).trans ?_)
  exact ⟨stackEq,savedRegs 2,savedRegs 3,savedRegs 4,savedRegs 5,
    savedRegs 6,savedRegs 7,savedRegs 8,savedRegs 9⟩

theorem Visit.counters (h : Visit c l v p y es u i s) (child : PowerRun r log) :
    (powered c s).reg 25 = BitVec.ofNat 64 i ∧ (powered c s).reg 26 = (Accumulator.temporary l v).base := by
  obtain ⟨_,_,_,_,_,_,pos,buf⟩ := h.ready
  have ret := child.result
  have savedRegs := ret.saved
  rw [r.cpu] at savedRegs
  have saved (z : CPU) :
      let q := Calls.entered (call .pow) c.base z
      q.reg 25 = z.reg 25 ∧ q.reg 26 = z.reg 26 := by
    simp (config := {decide := true}) [Calls.entered,CPU.reg,CPU.put]
  have eq := saved (args (tested s))
  exact ⟨(savedRegs 10).trans (eq.1.trans pos),
    (savedRegs 11).trans (eq.2.trans buf)⟩

#print axioms Visit.resume
#print axioms Visit.saved
#print axioms Visit.counters
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
