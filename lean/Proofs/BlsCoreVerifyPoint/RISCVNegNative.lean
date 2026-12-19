import Proofs.BlsCoreVerifyPoint.RISCVNegSite

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}


open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

open Crypto.BlsG1Neg.RISCV64Actual
open Crypto.BlsG1Neg.ARM64 (pointAt wholePoint coordinate)
open Crypto.BlsG1Double (readPoint)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (aligned_plus)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.BlsG2Uncompress.RISCV64 (poly_stable)

open Crypto.Kzg.G1Fft.RISCV64.Session.Neg (Route Serial cost)
variable {e : List (List Access)} {i : Crypto.BlsG1Neg.RISCV64Actual.Invocation base}

def NegRun (base : Addr) (s : CPU) (e : List (List Access)) (t : CPU) :=
  ∃ r : Crypto.BlsG1Neg.RISCV64Actual.Invocation base, r.cpu = s ∧ Route r e t

structure NegAnswer (s t : CPU) : Prop where
  returned : ReturnedTo s t
  access : Retained (memory s) (memory t)
  value : BlsG1Neg.Result (readPoint (memory s) (s.reg 10#5)) (readPoint (memory t) (s.reg 11#5))
  outside : ∀ p, ¬(frameRegion s).Contains p → ¬(wholePoint (s.reg 11#5)).Contains p →
    (memory t).cells p = (memory s).cells p

theorem neg_access (h : Route i e t) : Retained (memory i.cpu) (memory t) := by
  obtain ⟨_,_,_,path,_,rfl⟩ := h
  have stable := (poly_stable path.path.setup).trans
    ((poly_stable path.path.field).trans (poly_stable path.path.finish))
  exact ⟨stable.permissions,stable.keeps_read⟩

theorem neg_answer (h : Serial i e t) : NegAnswer i.cpu t := by
  have k := h.kept
  refine ⟨⟨k.pc,k.stack,k.vals,k.count,k.roots,?_,k.depth⟩,
    neg_access h.path,h.value,h.outside⟩
  obtain ⟨_,_,_,_,_,eq⟩ := h.path
  rw [eq]
  exact (native_result i).saved 5

theorem neg_native (left rightSite : Crypto.BlsG1Neg.RISCV64Actual.Invocation base)
    (pub : Crypto.BlsG1Neg.RISCV64Actual.SamePublic left rightSite) :
    ∃ e u v, List.length e ≤ cost ∧ NegRun base left.cpu e u ∧
      NegRun base rightSite.cpu e v ∧
      NegAnswer left.cpu u ∧ NegAnswer rightSite.cpu v := by
  obtain ⟨u,e,lrun⟩ := Crypto.Kzg.G1Fft.RISCV64.Session.Neg.run left
  obtain ⟨v,f,rrun⟩ := Crypto.Kzg.G1Fft.RISCV64.Session.Neg.run rightSite
  have same := lrun.path.public rrun.path pub
  subst f
  exact ⟨_,u,v,lrun.path.length,⟨left,rfl,lrun.path⟩,⟨rightSite,rfl,rrun.path⟩,
    neg_answer lrun,neg_answer rrun⟩

#print axioms neg_access
#print axioms neg_answer
#print axioms neg_native

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
