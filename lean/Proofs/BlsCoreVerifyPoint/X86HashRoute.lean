import Proofs.BlsCoreVerifyPoint.X86HashResult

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

open Crypto.BlsHashToG2Point.X86_64.Stages (suffixBound serial_pair)

def hashOK (l : Layout) := (BlsHashToG2Point.reference l.msg DST).toOption.isSome

structure ToGenerator (l : Layout) (msg : Input l.hash l.msg) (base : Val) (a s : Cpu) : Prop where
  progress : Progress l msg base a s Chunk.generator.start
  ready : BlsCoreVerifyPoint.Prepared l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)
  answer : BlsHashToG2Point.Answer l.hash (memory s) 0
  exactPoint : BlsHashToG2Point.ExactOutput l.hash (memory s)

def AfterHash (l : Layout) (msg : Input l.hash l.msg) (base : Val) (a s : Cpu) (ok : Bool) :=
  if ok then ToGenerator l msg base a s else AtExit l msg base a s

omit [FeatureProfile] in
theorem Hashed.code (h : Hashed l msg base a s) :
    s.regs.get .rax = if hashOK l then 0#64 else 10#64 := h.answer.1

omit [FeatureProfile] in
theorem Hashed.after (h : Hashed l msg base a s) {ok : Bool}
    (r : Routed l msg base a s t (next true ok))
    (status : s.regs.get .rax = (if ok then 0#64 else 10#64)) : AfterHash l msg base a t ok := by
  cases ok
  · exact ⟨r.toProgress,by rw [r.same];exact h.failed (by rw [status];decide)⟩
  · have codeEq : s.regs.get .rax = 0 := status
    exact ⟨r.toProgress,by rw [r.same];exact h.ready,by rw [r.same,← codeEq];exact h.answer,
      by rw [r.same];exact h.precise codeEq⟩

theorem Entry.hash (p : Entry l msg dst base hasADX auth a) (q : Entry l msg dst base hasADX auth b)
    (x : Negated l msg base a s) (y : Negated l msg base b t)
    (left : HashSite l msg dst (hashBase hasADX base) auth g (entered hasADX .hash s)) (rightSite : HashSite l msg dst (hashBase hasADX base) auth g (entered hasADX .hash t))
    (same : (a.regs.get .rsp) = (b.regs.get .rsp)) :
    ∃ front body back sa sb u v, List.length front ≤ 6 ∧
      List.length body ≤ hashCost g ∧ List.length back ≤ 2 ∧
      LinkedReplay (profileWrapperFamily hasADX base) auth s front (entered hasADX .hash s) ∧ LinkedReplay (profileWrapperFamily hasADX base) auth t front (entered hasADX .hash t) ∧
      Crypto.BlsHashToG2Point.X86_64.Stages.Serial (hashBase hasADX base) auth g msg dst (entered hasADX .hash s) body sa ∧
      Crypto.BlsHashToG2Point.X86_64.Stages.Serial (hashBase hasADX base) auth g msg dst (entered hasADX .hash t) body sb ∧
      LinkedReplay (profileWrapperFamily hasADX base) auth sa back u ∧ LinkedReplay (profileWrapperFamily hasADX base) auth sb back v ∧
      Crypto.BlsHashToG2Point.X86_64.Stages.Outcome l.hash (entered hasADX .hash s) sa ∧
      Crypto.BlsHashToG2Point.X86_64.Stages.Outcome l.hash (entered hasADX .hash t) sb ∧
      AfterHash l msg base a u (hashOK l) ∧ AfterHash l msg base b v (hashOK l) := by
  obtain ⟨front,n,i,j⟩ := x.progress.jump_pair p q .hash y.progress same
  obtain ⟨body,sa,sb,m,lft,rgt,ox,oy,r,w⟩ := hash_pair p q (x.arrive p) (y.arrive q) left rightSite
  obtain ⟨back,u,v,k,one,two,a₁,b₁⟩ := route_paired p q true (hashOK l) r.progress w.progress
    r.code w.code
  exact ⟨front,body,back,sa,sb,u,v,n,m,k,i,j,lft,rgt,one,two,ox,oy,r.after a₁ r.code,w.after b₁ w.code⟩

#print axioms Hashed.code
#print axioms Hashed.after
#print axioms Entry.hash

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
