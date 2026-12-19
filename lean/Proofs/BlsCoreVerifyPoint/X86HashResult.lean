import Proofs.BlsCoreVerifyPoint.X86ExactSerial
import Proofs.BlsCoreVerifyPoint.X86HashSite

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid)
open Crypto.BlsMillerLoop (flip)
open Crypto.BlsHashToG2Point (Footprint savedAt)
open Crypto.BlsXmd.X86_64 (Context rd wr)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
open Crypto.BlsHashToG2Point.X86_64.Stages (Supply HashImage Initial Inputs ReturnSlot callerLink)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

variable {top : Val} {ctx : Context} {g : Grant l.hash ctx top}

open Crypto.BlsHashToG2Point.X86_64.Stages (suffixBound serial_exact ExactState)

omit [FeatureProfile] in
theorem hash_returns (z : Crypto.BlsHashToG2Point.X86_64.Stages.Outcome l.hash s t) : ReturnedTo s t :=
  ⟨z.abi.pc,z.abi.stack,z.abi.preserved 0,z.abi.preserved 1,z.abi.preserved 2,z.abi.preserved 3,z.abi.preserved 4,z.abi.live⟩

structure Hashed (l : Layout) (msg : Input l.hash l.msg) (base : Val) (a s : Cpu) : Prop where
  progress : Progress l msg base a s (Wrapper.statusOffset true)
  ready : BlsCoreVerifyPoint.Prepared l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)
  answer : BlsHashToG2Point.Answer l.hash (memory s) (s.regs.get .rax)
  precise : ExactState l.hash s
  failed : s.regs.get .rax ≠ 0 → Result l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)

theorem HashInput.finish (p : Entry l msg dst base hasADX auth a) (h : HashInput l msg base a s)
    (z : Crypto.BlsHashToG2Point.X86_64.Stages.Outcome l.hash s t) (ex : ExactState l.hash t) : Hashed l msg base a t := by
  have r := h.arrived.landing
  obtain ⟨regs,pos⟩ := r.resume (hash_returns z)
  have frame := z.frame

  rw [r.sp] at frame
  obtain ⟨trail,ready,failed⟩ := hash_decision p.inputs.space (by change 16 ≤ 72;decide)
    (by change 2808 ≤ 3688;decide : 2808 ≤ (stack a).depth) frame h.ready z.answer
  exact ⟨⟨regs,pos,h.arrived.trail.trans trail⟩,ready,z.answer,ex,failed⟩

noncomputable def hashCost (g : Grant l.hash ctx top) :=
  21 + g.plan.workerCost + suffixBound + 8

theorem hash_pair (p : Entry l msg dst base hasADX auth a) (q : Entry l msg dst base hasADX auth b)
    (h : HashInput l msg base a s) (j : HashInput l msg base b t)
    (left : HashSite l msg dst (hashBase hasADX base) auth g s) (rightSite : HashSite l msg dst (hashBase hasADX base) auth g t) :
    ∃ e u v, List.length e ≤ hashCost g ∧
      Crypto.BlsHashToG2Point.X86_64.Stages.Serial (hashBase hasADX base) auth g msg dst s e u ∧ Crypto.BlsHashToG2Point.X86_64.Stages.Serial (hashBase hasADX base) auth g msg dst t e v ∧
      Crypto.BlsHashToG2Point.X86_64.Stages.Outcome l.hash s u ∧ Crypto.BlsHashToG2Point.X86_64.Stages.Outcome l.hash t v ∧
      Hashed l msg base a u ∧ Hashed l msg base b v := by
  obtain ⟨u,v,e,n,x,y,i,k,hx,hy⟩ := serial_exact (h.initial p left) (j.initial q rightSite)
    (h.link p left) (j.link q rightSite)
  exact ⟨e,u,v,n,x,y,i,k,h.finish p i hx,j.finish q k hy⟩

#print axioms hash_returns
#print axioms HashInput.finish
#print axioms hash_pair

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
