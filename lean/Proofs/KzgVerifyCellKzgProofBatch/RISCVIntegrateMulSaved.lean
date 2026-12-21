import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateMul

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 1300000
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
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.Kzg.FrMul.RISCV64 (Invocation leftRegion rightRegion resultRegion stackRegion)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
attribute [local irreducible] product mulEntry

open VerifyBlobKzgProofBatch.RISCV64.Multiply (out)
attribute [local irreducible] multiplied mulBase


private theorem mul_regs (s : CPU) (c : Context) :
    let w := Calls.entered (call .mul) c.base s
    Arrays.Keep s w ∧ w.reg 25 = s.reg 25 ∧ w.reg 26 = s.reg 26 ∧ w.reg 27 = s.reg 27 := by
  simp (config := {decide := true}) [Calls.entered,Arrays.Keep,CPU.put,CPU.reg]

theorem MulSite.saved (h : MulSite c l v p y es u i j sum coeff s)
    {log : Events} (ran : VerifyBlobKzgProofBatch.RISCV64.Multiply.Run h.child log) :
    Arrays.Keep s (multiplied c s) ∧
    (multiplied c s).reg 25 = BitVec.ofNat 64 i ∧
    (multiplied c s).reg 26 = (Accumulator.area l v).base ∧
    (multiplied c s).reg 27 = BitVec.ofNat 64 j := by
  have ret := ran.returned
  rw [h.machine] at ret
  have prior := h.factor.ready.1
  have fixed := VerifyBlobKzgProofBatch.RISCV64.WeightStage.childRegisters h.child
  rw [h.machine] at fixed
  have edge : Arrays.Keep (product s) (mulEntry c s) ∧
      (mulEntry c s).reg 25 = (product s).reg 25 ∧
      (mulEntry c s).reg 26 = (product s).reg 26 ∧ (mulEntry c s).reg 27 = (product s).reg 27 := by
    unfold mulEntry launch
    exact mul_regs _ _
  obtain ⟨_,_,_,_,_,_,first,second,third⟩ := h.factor.ready
  have reg := fixed
  unfold multiplied
  refine ⟨(prior.trans edge.1).trans ?_,?_,?_,?_⟩
  · exact ⟨ret.stack,reg.cfg,reg.blobs,reg.keys,reg.proofs,reg.scratch,reg.out,reg.count,reg.index⟩
  · exact reg.cg.trans (edge.2.1.trans first)
  · exact reg.pg.trans (edge.2.2.1.trans second)
  · exact reg.zs.trans (edge.2.2.2.trans third)

#print axioms MulSite.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
