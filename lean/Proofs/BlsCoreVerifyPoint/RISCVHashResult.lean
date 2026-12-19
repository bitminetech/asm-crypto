import Proofs.BlsCoreVerifyPoint.RISCVExactSerial
import Proofs.BlsCoreVerifyPoint.RISCVHashSite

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

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid)
open Crypto.BlsMillerLoop (flip)
open Crypto.BlsHashToG2Point (Footprint savedAt)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsHashToG2Point.RISCV64.Stages (Supply HashImage Initial Inputs CofactorSpace)

variable {top : Addr} {ctx : Context} {g : Grant l.hash ctx top} {sc : BorrowScope}

open Crypto.BlsHashToG2Point.RISCV64.Stages (suffixBound serial_exact ExactState)

theorem hash_returns (z : Crypto.BlsHashToG2Point.RISCV64.Stages.Outcome l.hash s t) : ReturnedTo s t :=
  ⟨z.returned,z.abi.stack,z.abi.saved 2,z.abi.saved 3,z.abi.saved 4,z.abi.saved 5,z.abi.saved 6⟩

structure Hashed (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a s : CPU) : Prop where
  progress : Progress l msg base a s (Wrapper.statusOffset true)
  ready : BlsCoreVerifyPoint.Prepared l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)
  answer : BlsHashToG2Point.Answer l.hash (memory s) (s.reg 10#5)
  precise : ExactState l.hash s
  failed : s.reg 10#5 ≠ 0 → Result l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)

theorem HashInput.finish (p : Entry l msg dst base a) (h : HashInput l msg base a s)
    (z : Crypto.BlsHashToG2Point.RISCV64.Stages.Outcome l.hash s t) (ex : ExactState l.hash t) : Hashed l msg base a t := by
  have r := h.arrived.landing
  obtain ⟨regs,pos⟩ := r.resume (hash_returns z)
  have frame := z.frame
  change Footprint l.hash (s.reg 2#5) 3088 s.mem t.mem _ at frame
  rw [r.sp] at frame
  obtain ⟨trail,ready,failed⟩ := hash_decision p.inputs.space (by change 16 ≤ 128;decide)
    (by change 3088 ≤ 3952;decide : 3088 ≤ (stack a).depth) frame h.ready z.answer
  exact ⟨⟨regs,pos,h.arrived.trail.trans trail⟩,ready,z.answer,ex,failed⟩

noncomputable def hashCost (g : Grant l.hash ctx top) :=
  31 + g.plan.workerCost + suffixBound + 15

theorem hash_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : HashInput l msg base a s) (j : HashInput l msg base b t)
    (left : HashSite l msg dst (hashBase base) sc g s) (rightSite : HashSite l msg dst (hashBase base) sc g t) (ram : CofactorSpace l.hash (hashBase base) top sc) :
    ∃ e u v, List.length e ≤ hashCost g ∧
      Crypto.BlsHashToG2Point.RISCV64.Stages.Serial (hashBase base) sc g msg dst s e u ∧ Crypto.BlsHashToG2Point.RISCV64.Stages.Serial (hashBase base) sc g msg dst t e v ∧
      Crypto.BlsHashToG2Point.RISCV64.Stages.Outcome l.hash s u ∧ Crypto.BlsHashToG2Point.RISCV64.Stages.Outcome l.hash t v ∧
      Hashed l msg base a u ∧ Hashed l msg base b v := by
  obtain ⟨u,v,e,n,x,y,i,k,hx,hy⟩ := serial_exact (h.initial p left) (j.initial q rightSite)
    ram left.resume rightSite.resume
  exact ⟨e,u,v,n,x,y,i,k,h.finish p i hx,j.finish q k hy⟩

#print axioms hash_returns
#print axioms HashInput.finish
#print axioms hash_pair

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
