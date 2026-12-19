import Proofs.BlsCoreVerifyPoint.ARMHashResult

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid)
open Crypto.BlsMillerLoop (flip)
open Crypto.BlsHashToG2Point (Footprint savedAt)
open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point.ARM64 (Grant)
open Crypto.BlsHashToG2Point.ARM64.Stages (Supply HashImage Initial Inputs)

variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}

open Crypto.BlsHashToG2Point.ARM64.Stages (suffixBound serial_pair)

def hashOK (l : Layout) := (BlsHashToG2Point.reference l.msg DST).toOption.isSome

structure ToGenerator (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a s : State) : Prop where
  progress : Progress l msg base a s Chunk.generator.start
  ready : BlsCoreVerifyPoint.Prepared l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)
  answer : BlsHashToG2Point.Answer l.hash (memory s) 0
  exactPoint : BlsHashToG2Point.ExactOutput l.hash (memory s)

def AfterHash (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a s : State) (ok : Bool) :=
  if ok then ToGenerator l msg base a s else AtExit l msg base a s

theorem Hashed.code (h : Hashed l msg base a s) :
    s.readReg64 .x0 = if hashOK l then 0#64 else 10#64 := h.answer.1

theorem Hashed.after (h : Hashed l msg base a s) {ok : Bool}
    (r : Routed l msg base a s t (next true ok))
    (status : s.readReg64 .x0 = (if ok then 0#64 else 10#64)) : AfterHash l msg base a t ok := by
  cases ok
  · exact ⟨r.toProgress,by rw [r.same];exact h.failed (by rw [status];decide)⟩
  · have codeEq : s.readReg64 .x0 = 0 := status
    exact ⟨r.toProgress,by rw [r.same];exact h.ready,by rw [r.same,← codeEq];exact h.answer,
      by rw [r.same];exact h.precise codeEq⟩

theorem Entry.hash (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Negated l msg base a s) (y : Negated l msg base b t)
    (left : HashSite l msg dst (hashBase base) g (entered .hash s)) (rightSite : HashSite l msg dst (hashBase base) g (entered .hash t))
    (same : (a.sp) = (b.sp)) :
    ∃ front body back sa sb u v, List.length front ≤ 6 ∧
      List.length body ≤ hashCost g ∧ List.length back ≤ 2 ∧
      LinkedExecution (imageAt base) s front (entered .hash s) ∧ LinkedExecution (imageAt base) t front (entered .hash t) ∧
      Crypto.BlsHashToG2Point.ARM64.Stages.Serial (hashBase base) g msg dst (entered .hash s) body sa ∧
      Crypto.BlsHashToG2Point.ARM64.Stages.Serial (hashBase base) g msg dst (entered .hash t) body sb ∧
      LinkedExecution (imageAt base) sa back u ∧ LinkedExecution (imageAt base) sb back v ∧
      Crypto.BlsHashToG2Point.ARM64.Stages.Outcome l.hash ctx (entered .hash s) sa ∧
      Crypto.BlsHashToG2Point.ARM64.Stages.Outcome l.hash ctx (entered .hash t) sb ∧
      AfterHash l msg base a u (hashOK l) ∧ AfterHash l msg base b v (hashOK l) := by
  obtain ⟨front,n,i,j⟩ := x.progress.jump_pair p q .hash y.progress same
  obtain ⟨body,sa,sb,m,lft,rgt,ox,oy,r,w⟩ := hash_pair p q (x.arrive p) (y.arrive q) left rightSite
  obtain ⟨back,u,v,k,one,two,a₁,b₁⟩ := route_paired p q true (hashOK l) r.progress w.progress
    r.code w.code same
  exact ⟨front,body,back,sa,sb,u,v,n,m,k,i,j,lft,rgt,one,two,ox,oy,r.after a₁ r.code,w.after b₁ w.code⟩

#print axioms Hashed.code
#print axioms Hashed.after
#print axioms Entry.hash

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
