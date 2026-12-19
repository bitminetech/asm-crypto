import Proofs.BlsCoreVerifyPoint.RISCVProgress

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


def parseOK (l : Layout) (a : CPU) := (BlsG2Uncompress.reference (wire l (memory a))).isSome

def AtExit (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a s : CPU) :=
  Progress l msg base a s 220 ∧ Result l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)

def AfterParse (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a s : CPU) (ok : Bool) :=
  if ok then Progress l msg base a s CallSite.group.start ∧ Parsed l (wire l (memory a)) (memory s)
  else AtExit l msg base a s

theorem Decoded.code (h : Decoded l msg base a s) :
    s.reg 10#5 = if parseOK l a then 0#64 else 10#64 := h.status

theorem Decoded.after (h : Decoded l msg base a s) {ok : Bool}
    (r : Routed l msg base a s t (next false ok))
    (status : s.reg 10#5 = (if ok then 0#64 else 10#64)) : AfterParse l msg base a t ok := by
  cases ok
  · exact ⟨r.toProgress,by rw [r.same];exact h.bad (by rw [status];decide)⟩
  · exact ⟨r.toProgress,by rw [r.same];exact h.good status⟩

theorem parse_paired (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Decoded l msg base a s) (y : Decoded l msg base b t)
    (sig : wire l (memory a) = wire l (memory b)) :
    ∃ log u v, List.length log ≤ 2 ∧ Replay base s log u ∧ Replay base t log v ∧
      AfterParse l msg base a u (parseOK l a) ∧ AfterParse l msg base b v (parseOK l a) := by
  have ok : parseOK l a = parseOK l b := by unfold parseOK;rw [sig]
  have ys := y.code
  rw [← ok] at ys
  obtain ⟨log,u,v,n,lft,rgt,i,j⟩ := route_paired p q false (parseOK l a)
    x.progress y.progress x.code ys
  exact ⟨log,u,v,n,lft,rgt,x.after i x.code,y.after j ys⟩

theorem Entry.parse (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (left : ParserSite (parserBase base) (launch base a)) (rightSite : ParserSite (parserBase base) (launch base b))
    (same : a.reg 2#5 = b.reg 2#5) (sig : wire l (memory a) = wire l (memory b)) :
    ∃ front body back sa sb u v, List.length front ≤ 27 ∧
      List.length body ≤ Crypto.BlsG2Uncompress.RISCV64.instructionBound ∧
      List.length back ≤ 2 ∧
      Replay base a front (launch base a) ∧ Replay base b front (launch base b) ∧
      ParseRun (parserBase base) (launch base a) body sa ∧ ParseRun (parserBase base) (launch base b) body sb ∧
      Replay base sa back u ∧ Replay base sb back v ∧
      CodeLoadedAt base sa ∧ CodeLoadedAt base sb ∧
      AfterParse l msg base a u (parseOK l a) ∧ AfterParse l msg base b v (parseOK l a) := by
  obtain ⟨front,n,i,j⟩ := p.begin_pair q same
  obtain ⟨body,sa,sb,m,lft,rgt,x,y⟩ := p.decode_pair q left rightSite same sig
  obtain ⟨back,u,v,k,r,w,g,h⟩ := parse_paired p q x y sig
  exact ⟨front,body,back,sa,sb,u,v,n,m,k,i,j,lft,rgt,r,w,
    p.image _ (x.progress.effect p),q.image _ (y.progress.effect q),g,h⟩

#print axioms Decoded.code
#print axioms Decoded.after
#print axioms parse_paired
#print axioms Entry.parse

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
