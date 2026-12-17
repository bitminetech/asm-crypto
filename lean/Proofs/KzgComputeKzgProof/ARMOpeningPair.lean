import Proofs.KzgComputeKzgProof.ARMOpeningRun
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ProofImpl.ARM64
theorem point_limit (x y : Context) :
    instructionBound x = instructionBound y := by
  simp only [instructionBound,linearBound,loopCost,writeCost,nativeLoop,evalCost,batchCost,Request.batch,
    Evaluate.ARM64.instructionBound,
    Evaluate.ARM64.suffixCost,
    Evaluate.ARM64.coreCost,
    Evaluate.ARM64.missCost,
    Evaluate.ARM64.loopsCost,
    Evaluate.ARM64.batchCost,
    BatchInverse.ARM64.instructionBound,
    Evaluate.batchCall,
    QuotientInDomain.ARM64.instructionBound,
    QuotientInDomain.ARM64.suffixCost,
    QuotientInDomain.ARM64.loopsCost,
    QuotientInDomain.ARM64.batchCost,
    QuotientInDomain.batchCall]
  <;> rfl
end Crypto.Kzg.ProofImpl.ARM64

namespace Crypto.Kzg.ComputeKzgProof.ARM64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Arm64 (State)

variable {rom : Region → Prop} {base : Word} {s u v : State} {size : Nat} {c : Invocation rom base s size}

noncomputable def openingLimit (c : Invocation rom base s size) :=
  Crypto.Kzg.ProofImpl.ARM64.instructionBound (openingContext c s)

variable {t : State} {d : Invocation rom base t size} {st st' : TrustedSetup}

theorem opening_pair (a : Opening c st u) (b : Opening d st' v)
    (env : Environment rom base s size) (other : Environment rom base t size) (tick : Nat)
    (pub : Public s t size) (link : u.readReg64 .lr = v.readReg64 .lr) :
    ∃ es x y , es.length ≤ openingLimit c ∧
      OpeningRun a env tick es x ∧
      OpeningRun b other tick es y := by
  have publicFacts : Crypto.Kzg.ProofImpl.ARM64.Public (openingContext c u) (openingContext d v) := by
    refine ⟨a.args.pc.trans b.args.pc.symm,?_,?_⟩
    · change Crypto.Kzg.ProofImpl.ARM64.layoutAt u = Crypto.Kzg.ProofImpl.ARM64.layoutAt v
      unfold Crypto.Kzg.ProofImpl.ARM64.layoutAt
      rw [a.call.stack,b.call.stack,pub.stack_eq]
    · rw [a.req,b.req,pub.areas]
  have same : Crypto.Kzg.ProofImpl.ARM64.SameCaller (a.caller) (b.caller) := by
    refine ⟨publicFacts,rfl,?_,?_,link⟩
    · have z := a.scalar
      rw [pub.areas,pub.point] at z
      exact a.point.trans (by rw [pub.areas]; exact (z.same b.scalar).trans b.point.symm)
    · have q := a.parsed
      rw [pub.areas,pub.blob] at q
      exact a.polynomial.trans (by rw [pub.areas];exact (q.equal b.parsed).trans b.polynomial.symm)
  obtain ⟨x,y,es,p,q,lim,r,t',h,k⟩ :=
    Crypto.Kzg.ProofImpl.ARM64.point_pair (a.caller) (b.caller) (a.context env tick) (b.context other tick) same
  have len : es.length ≤ Crypto.Kzg.ProofImpl.ARM64.instructionBound (openingContext c u) := lim
  rw [Crypto.Kzg.ProofImpl.ARM64.point_limit (openingContext c u) (openingContext c s)] at len
  exact ⟨es,x,y,len,
    opening_adapt a env tick es x p r h,
    opening_adapt b other tick es y q t' k⟩

#print axioms opening_pair

end Crypto.Kzg.ComputeKzgProof.ARM64
