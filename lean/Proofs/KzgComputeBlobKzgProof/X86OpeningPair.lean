import Proofs.KzgComputeKzgProof.X86OpeningPair
import Proofs.KzgComputeBlobKzgProof.X86OpeningRun
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open EthLib.Cryptography.Kzg (TrustedSetup)
open X86 (Cpu Val)

variable {rom : Region → Prop} {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat} {c : Invocation rom profile base s size}

noncomputable def openingLimit (c : Invocation rom profile base s size) :=
  Crypto.Kzg.ProofImpl.X86_64.instructionBound (openingContext c s)

variable {t : Cpu} {d : Invocation rom profile base t size} {st st' : TrustedSetup}

theorem opening_pair (a : Opening c st u) (b : Opening d st' v)
    (env : Environment c) (other : Environment d) (tick : Nat)
    (pub : Public s t size) :
    ∃ es x y , es.length ≤ openingLimit c ∧
      OpeningRun a env tick es x ∧
      OpeningRun b other tick es y := by
  have publicFacts : Crypto.Kzg.ProofImpl.X86_64.Public (openingContext c u) (openingContext d v) := by
    refine ⟨a.args.pc.trans b.args.pc.symm,?_,?_,rfl⟩
    · change Crypto.Kzg.ProofImpl.X86_64.layoutAt u = Crypto.Kzg.ProofImpl.X86_64.layoutAt v
      unfold Crypto.Kzg.ProofImpl.X86_64.layoutAt
      rw [a.call.stack,b.call.stack,pub.stack_eq]
    · rw [a.req,b.req,pub.areas]
  have same : Crypto.Kzg.ProofImpl.X86_64.SameCaller (a.caller) (b.caller) := by
    refine ⟨publicFacts,rfl,?_,?_⟩
    · have z := a.scalar
      rw [pub.areas,pub.blob,pub.point] at z
      exact a.point.trans (by rw [pub.areas]; exact (z.same b.scalar).trans b.point.symm)
    · have q := a.parsed
      rw [pub.areas,pub.blob] at q
      exact a.polynomial.trans (by rw [pub.areas];exact (q.equal b.parsed).trans b.polynomial.symm)
  obtain ⟨x,y,es,p,q,lim,r,t',h,k⟩ :=
    Crypto.Kzg.ProofImpl.X86_64.scheduled_pair (a.caller) (b.caller) (a.context env tick) (b.context other tick) same
  have len : es.length ≤ Crypto.Kzg.ProofImpl.X86_64.instructionBound (openingContext c u) := lim
  rw [Crypto.Kzg.ProofImpl.X86_64.point_limit (openingContext c u) (openingContext c s) rfl] at len
  exact ⟨es,x,y,len,
    opening_adapt a env tick es x p r h,
    opening_adapt b other tick es y q t' k⟩

#print axioms opening_pair

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
