import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerFrame

import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightRegisters

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open EthLib.Cryptography.Bls (Fr)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open Crypto.Kzg.FrMul.RISCV64 (Invocation leftRegion rightRegion resultRegion stackRegion)
open VerifyBlobKzgProofBatch.RISCV64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch.RISCV64.Multiply (Log Run out cost pair)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : CPU} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : CPU}

attribute [local irreducible] args tested launch result

private theorem entered (s : CPU) (c : Context) :
    let w := Calls.entered call c.base s
    Arrays.Keep s w ∧ w.reg 25 = s.reg 25 ∧ w.reg 26 = s.reg 26 := by
  simp (config := {decide := true}) [Calls.entered,Arrays.Keep,CPU.put,CPU.reg]

theorem Site.saved (h : Site c l v u p x i s) {es : Log} (ran : Run h.child es) :
    Arrays.Keep s (result c s) ∧ (result c s).reg 25 = s.reg 25 ∧ (result c s).reg 26 = s.reg 26 := by
  have ret := ran.returned
  rw [h.machine] at ret
  have prior := h.visit.ready.1
  have fixed := VerifyBlobKzgProofBatch.RISCV64.WeightStage.childRegisters h.child
  rw [h.machine] at fixed
  have edge : Arrays.Keep (args (tested s)) (launch c s) ∧
      (launch c s).reg 25 = (args (tested s)).reg 25 ∧
      (launch c s).reg 26 = (args (tested s)).reg 26 := by
    unfold launch; exact entered _ _
  obtain ⟨_,_,_,_,_,_,first,second⟩ := args_effect (tested s)
  have test := h.visit.cursor.effect.2.2.2
  have reg := fixed
  unfold result
  refine ⟨(prior.trans edge.1).trans ?_,?_,?_⟩
  · exact ⟨ret.stack,reg.cfg,reg.blobs,reg.keys,reg.proofs,reg.scratch,reg.out,reg.count,reg.index⟩
  · exact reg.cg.trans (edge.2.1.trans (first.trans test.1))
  · exact reg.pg.trans (edge.2.2.trans (second.trans test.2))

theorem Site.bank (h : Site c l v u p x i s) {es : Log} (ran : Run h.child es) :
    Bank l v (stack u) p (result c s) :=
  h.visit.cursor.bank.transfer (h.saved ran).1 h.localFrame

#print axioms Site.saved
#print axioms Site.bank
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
