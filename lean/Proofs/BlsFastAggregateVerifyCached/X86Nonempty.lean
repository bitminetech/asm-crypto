import Proofs.BlsFastAggregateVerifyCached.X86AfterLoop

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}


open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
variable {top : Address} {ctx : Context} {g : l.fits → Grant l.hash ctx top}


theorem Setup.nonempty (p : Setup l msg dst base auth g a) (p₂ : Setup l msg dst base auth g b) (pub : Same l a b) (fit : l.fits) (more : l.table.indices ≠ [])  :
    ∃ e u v, Full base auth g msg dst a e u ∧ Full base auth g msg dst b e v ∧
      Outcome l a u ∧ Outcome l b v ∧ List.length e ≤ loopBound hasADX l + (BlsCoreVerifyPoint.X86_64.Stages.instructionBound (g fit) + 57) := by
  have h := p.loop fit more
  have r := p₂.loop fit more
  obtain ⟨e,x,y,ra,rb,k,za,zb⟩ := h.toLoopSite.visit_pair r.toLoopSite pub.sp p.direction p₂.direction fit more
    h.table (r.table.change_keys pub.key) (p.valid fit more) (p₂.valid fit more) pub.hits
  rw [pub.key.aggregate_eq,pub.key.visit_eq] at zb
  obtain ⟨f,u,v,qa,qb,oa,ob,nf⟩ := p.after_loop p₂ pub fit more za zb
  exact ⟨e ++ f,u,v,.append (.outer ra) qa,.append (.outer rb) qb,oa,ob,
    by rw [List.length_append];exact Nat.add_le_add k nf⟩

#print axioms Setup.nonempty

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
