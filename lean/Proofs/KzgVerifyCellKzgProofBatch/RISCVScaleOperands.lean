import Proofs.KzgVerifyCellKzgProofBatch.RISCVScaleFactor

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
open EthLib.Cryptography.Bls (Fr)

open Crypto.Kzg.FrMul.RISCV64 (leftRegion rightRegion resultRegion)
variable (h : Factor c l v p y es u i s)
include h
attribute [local irreducible] mulArgs

theorem Factor.fields :
    (mulEntry c s).reg 10 = (Powers.cell l v i).base ∧
    (mulEntry c s).reg 11 = (Accumulator.temporary l v).base ∧
    (mulEntry c s).reg 12 = (Scaling.cell l v i).base ∧
    (mulEntry c s).reg 2 = (stack u).body ∧
    (mulEntry c s).reg 1 = CellRoutine.link 4 (call .mul) c.base := by
  obtain ⟨keep,_,_,a,b,d,_⟩ := h.ready
  have fields (z : CPU) :
      let q := Calls.entered (call .mul) c.base z
      q.reg 10 = z.reg 10 ∧ q.reg 11 = z.reg 11 ∧ q.reg 12 = z.reg 12 ∧
      q.reg 2 = z.reg 2 ∧ q.reg 1 = CellRoutine.link 4 (call .mul) c.base := by
    simp (config := {decide := true}) [Calls.entered,CPU.reg,CPU.put]
  obtain ⟨aa,bb,dd,stack,link⟩ := fields (mulArgs s)
  exact ⟨aa.trans a,bb.trans b,dd.trans d,stack.trans (keep.1.trans h.tick.bank.sp),link⟩


theorem Factor.altered :
    (mulEntry c s).mem = s.mem := by
  have mem (b : CellRoutine.Call) (z : CPU) : (Calls.entered b c.base z).mem = z.mem := by
    simp (config := {decide := true}) [Calls.entered,CPU.put]
  unfold mulEntry launch
  rw [mem,h.ready.2.1]

attribute [local irreducible] mulEntry

theorem Factor.inputs :
    Unchanged s.mem (mulEntry c s).mem (l.scratch v) := by
  rw [h.altered]
  exact fun _ _ => rfl

theorem Factor.regions :
    leftRegion (mulEntry c s) = Powers.cell l v i ∧
    rightRegion (mulEntry c s) = Accumulator.temporary l v ∧
    resultRegion (mulEntry c s) = Scaling.cell l v i := by
  obtain ⟨a,b,d,_⟩ := h.fields
  exact ⟨congrArg (fun q => (⟨q,32⟩ : Region)) a,congrArg (fun q => (⟨q,32⟩ : Region)) b,
    congrArg (fun q => (⟨q,32⟩ : Region)) d⟩

#print axioms Factor.fields
#print axioms Factor.altered
#print axioms Factor.inputs
#print axioms Factor.regions
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
