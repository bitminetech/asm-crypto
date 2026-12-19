import Proofs.BlsCoreVerifyPoint.RISCVHashResult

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

open Crypto.BlsHashToG2Point.RISCV64.Stages (suffixBound serial_pair)

def hashOK (l : Layout) := (BlsHashToG2Point.reference l.msg DST).toOption.isSome

structure ToGenerator (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a s : CPU) : Prop where
  progress : Progress l msg base a s Chunk.generator.start
  ready : BlsCoreVerifyPoint.Prepared l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)
  answer : BlsHashToG2Point.Answer l.hash (memory s) 0
  exactPoint : BlsHashToG2Point.ExactOutput l.hash (memory s)

def AfterHash (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a s : CPU) (ok : Bool) :=
  if ok then ToGenerator l msg base a s else AtExit l msg base a s

theorem Hashed.code (h : Hashed l msg base a s) :
    s.reg 10#5 = if hashOK l then 0#64 else 10#64 := h.answer.1

theorem Hashed.after (h : Hashed l msg base a s) {ok : Bool}
    (r : Routed l msg base a s t (next true ok))
    (status : s.reg 10#5 = (if ok then 0#64 else 10#64)) : AfterHash l msg base a t ok := by
  cases ok
  · exact ⟨r.toProgress,by rw [r.same];exact h.failed (by rw [status];decide)⟩
  · have codeEq : s.reg 10#5 = 0 := status
    exact ⟨r.toProgress,by rw [r.same];exact h.ready,by rw [r.same,← codeEq];exact h.answer,
      by rw [r.same];exact h.precise codeEq⟩

theorem Entry.hash (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Negated l msg base a s) (y : Negated l msg base b t)
    (left : HashSite l msg dst (hashBase base) sc g (entered .hash base s)) (rightSite : HashSite l msg dst (hashBase base) sc g (entered .hash base t))
    (ram : CofactorSpace l.hash (hashBase base) top sc) (same : (a.reg 2#5) = (b.reg 2#5)) :
    ∃ front body back sa sb u v, List.length front ≤ 7 ∧
      List.length body ≤ hashCost g ∧ List.length back ≤ 2 ∧
      Replay base s front (entered .hash base s) ∧ Replay base t front (entered .hash base t) ∧
      Crypto.BlsHashToG2Point.RISCV64.Stages.Serial (hashBase base) sc g msg dst (entered .hash base s) body sa ∧
      Crypto.BlsHashToG2Point.RISCV64.Stages.Serial (hashBase base) sc g msg dst (entered .hash base t) body sb ∧
      Replay base sa back u ∧ Replay base sb back v ∧
      Crypto.BlsHashToG2Point.RISCV64.Stages.Outcome l.hash (entered .hash base s) sa ∧
      Crypto.BlsHashToG2Point.RISCV64.Stages.Outcome l.hash (entered .hash base t) sb ∧
      CodeLoadedAt base sa ∧ CodeLoadedAt base sb ∧
      AfterHash l msg base a u (hashOK l) ∧ AfterHash l msg base b v (hashOK l) := by
  obtain ⟨front,n,i,j⟩ := x.progress.jump_pair p q .hash y.progress same
  obtain ⟨body,sa,sb,m,lft,rgt,ox,oy,r,w⟩ := hash_pair p q (x.arrive p) (y.arrive q) left rightSite ram
  obtain ⟨back,u,v,k,one,two,a₁,b₁⟩ := route_paired p q true (hashOK l) r.progress w.progress
    r.code w.code
  exact ⟨front,body,back,sa,sb,u,v,n,m,k,i,j,lft,rgt,one,two,ox,oy,
    p.image _ (r.progress.effect p),q.image _ (w.progress.effect q),r.after a₁ r.code,w.after b₁ w.code⟩

#print axioms Hashed.code
#print axioms Hashed.after
#print axioms Entry.hash

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
