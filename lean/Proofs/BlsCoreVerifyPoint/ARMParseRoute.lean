import Proofs.BlsCoreVerifyPoint.ARMProgress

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


def parseOK (l : Layout) (a : State) := (BlsG2Uncompress.reference (wire l (memory a))).isSome

def Rejected (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a s : State) :=
  Progress l msg base a s 328 ∧ Result l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)

def AfterParse (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a s : State) (ok : Bool) :=
  if ok then Progress l msg base a s CallSite.group.start ∧ Parsed l (wire l (memory a)) (memory s)
  else Rejected l msg base a s

theorem Decoded.code (h : Decoded l msg base a s) :
    s.readReg64 .x0 = if parseOK l a then 0#64 else 10#64 := h.status

theorem Decoded.after (h : Decoded l msg base a s) {ok : Bool}
    (r : Routed l msg base a s t (next false ok))
    (status : s.readReg64 .x0 = (if ok then 0#64 else 10#64)) : AfterParse l msg base a t ok := by
  cases ok
  · exact ⟨r.toProgress,by rw [r.same];exact h.bad (by rw [status];decide)⟩
  · exact ⟨r.toProgress,by rw [r.same];exact h.good status⟩

theorem parse_paired (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Decoded l msg base a s) (y : Decoded l msg base b t)
    (same : a.sp = b.sp) (sig : wire l (memory a) = wire l (memory b)) :
    ∃ log u v, List.length log ≤ 2 ∧ LinkedExecution (imageAt base) s log u ∧ LinkedExecution (imageAt base) t log v ∧
      AfterParse l msg base a u (parseOK l a) ∧ AfterParse l msg base b v (parseOK l a) := by
  have ok : parseOK l a = parseOK l b := by unfold parseOK;rw [sig]
  have ys := y.code
  rw [← ok] at ys
  obtain ⟨log,u,v,n,lft,rgt,i,j⟩ := route_paired p q false (parseOK l a)
    x.progress y.progress x.code ys same
  exact ⟨log,u,v,n,lft,rgt,x.after i x.code,y.after j ys⟩

theorem Entry.parse (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (left : ParserSite (parserBase base) (launch a)) (rightSite : ParserSite (parserBase base) (launch b))
    (same : a.sp = b.sp) (sig : wire l (memory a) = wire l (memory b)) :
    ∃ front body back sa sb u v, List.length front ≤ 20 ∧
      List.length body ≤ Crypto.BlsG2Uncompress.ARM64.pairedBound ∧
      List.length back ≤ 2 ∧
      LinkedExecution (imageAt base) a front (launch a) ∧ LinkedExecution (imageAt base) b front (launch b) ∧
      ParseRun (parserBase base) (launch a) body sa ∧ ParseRun (parserBase base) (launch b) body sb ∧
      LinkedExecution (imageAt base) sa back u ∧ LinkedExecution (imageAt base) sb back v ∧
      AfterParse l msg base a u (parseOK l a) ∧ AfterParse l msg base b v (parseOK l a) := by
  obtain ⟨front,n,i,j⟩ := p.begin_pair q same
  obtain ⟨body,sa,sb,m,lft,rgt,x,y⟩ := p.decode_pair q left rightSite same sig
  obtain ⟨back,u,v,k,r,w,g,h⟩ := parse_paired p q x y same sig
  exact ⟨front,body,back,sa,sb,u,v,n,m,k,i,j,lft,rgt,r,w,g,h⟩

#print axioms Decoded.code
#print axioms Decoded.after
#print axioms parse_paired
#print axioms Entry.parse

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
