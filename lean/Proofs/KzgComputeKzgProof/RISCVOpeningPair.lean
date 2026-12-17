import Proofs.KzgComputeKzgProof.RISCVOpeningRun
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ProofImpl.RISCV64
theorem point_limit (x y : Context) :
    instructionBound x = instructionBound y := by
  simp only [instructionBound,evalCost,batchCost,Request.batch,
    evalCost,
    Evaluate.RISCV64.instructionBound,
    Evaluate.RISCV64.suffixCost,
    Evaluate.RISCV64.coreCost,
    Evaluate.RISCV64.missCost,
    Evaluate.RISCV64.loopsCost,
    Evaluate.RISCV64.batchCost,
    BatchInverse.RISCV64.instructionBound,
    Evaluate.batchCall,
    hitMeter,
    QuotientInDomain.RISCV64.instructionBound,
    QuotientInDomain.RISCV64.suffixCost,
    QuotientInDomain.RISCV64.loopsCost,
    QuotientInDomain.RISCV64.batchCost,
    QuotientInDomain.batchCall]
  <;> rfl
end Crypto.Kzg.ProofImpl.RISCV64

namespace Crypto.Kzg.ComputeKzgProof.RISCV64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort

variable {rom : Region → Prop} {base : Addr} {s u v : CPU} {size : Nat} {c : Invocation rom base s size}

noncomputable def openingLimit (c : Invocation rom base s size) :=
  Crypto.Kzg.ProofImpl.RISCV64.instructionBound (openingContext c s)

variable {t : CPU} {d : Invocation rom base t size} {st st' : TrustedSetup}

theorem opening_pair (a : Opening c st u) (b : Opening d st' v)
    (env : Environment rom base s size) (other : Environment rom base t size) (tick : Nat)
    {m n : Machine} (board : ScalarBoard m) (state : StateAgrees m u)
    (bd : ScalarBoard n) (initial : StateAgrees n v)
    (pub : Public s t size) :
    ∃ es x y i j , es.length ≤ openingLimit c ∧
      OpeningRun a env tick board state es i x ∧
      OpeningRun b other tick bd initial es j y := by
  have publicFacts : Crypto.Kzg.ProofImpl.RISCV64.Public (openingContext c u) (openingContext d v) := by
    refine ⟨a.args.pc.trans b.args.pc.symm,?_,?_⟩
    · change Crypto.Kzg.ProofImpl.RISCV64.layoutAt u = Crypto.Kzg.ProofImpl.RISCV64.layoutAt v
      unfold Crypto.Kzg.ProofImpl.RISCV64.layoutAt
      rw [a.call.stack,b.call.stack,pub.stack_eq]
    · rw [a.req,b.req,pub.areas]
  have same : Crypto.Kzg.ProofImpl.RISCV64.SameCaller (a.caller env board state) (b.caller other bd initial) := by
    refine ⟨publicFacts,rfl,?_,?_⟩
    · have z := a.scalar
      rw [pub.areas,pub.point] at z
      exact a.point.trans (by rw [pub.areas]; exact (z.same b.scalar).trans b.point.symm)
    · have q := a.parsed
      rw [pub.areas,pub.blob] at q
      exact a.polynomial.trans (by rw [pub.areas];exact (q.equal b.parsed).trans b.polynomial.symm)
  obtain ⟨x,y,es,i,j,p,q,lim,r,t',h,k,g,l⟩ :=
    Crypto.Kzg.ProofImpl.RISCV64.point_pair (a.caller env board state) (b.caller other bd initial) (a.context env tick board state) (b.context other tick bd initial) same
  have len : es.length ≤ Crypto.Kzg.ProofImpl.RISCV64.instructionBound (openingContext c u) := lim
  rw [Crypto.Kzg.ProofImpl.RISCV64.point_limit (openingContext c u) (openingContext c s)] at len
  exact ⟨es,x,y,i,j,len,
    opening_adapt a env tick board state es i x p r h g,
    opening_adapt b other tick bd initial es j y q t' k l⟩

#print axioms opening_pair

end Crypto.Kzg.ComputeKzgProof.RISCV64
