import Proofs.BlsCoreVerifyPoint.X86Progress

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


def parseOK (l : Layout) (a : Cpu) := (BlsG2Uncompress.reference (wire l (memory a))).isSome

def Rejected (l : Layout) (msg : Input l.hash l.msg) (base : Val) (a s : Cpu) :=
  Progress l msg base a s 671 ∧ Result l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)

def AfterParse (l : Layout) (msg : Input l.hash l.msg) (base : Val) (a s : Cpu) (ok : Bool) :=
  if ok then Progress l msg base a s CallSite.group.start ∧ Parsed l (wire l (memory a)) (memory s)
  else Rejected l msg base a s

theorem Decoded.code (h : Decoded l msg base a s) :
    s.regs.get .rax = if parseOK l a then 0#64 else 10#64 := h.status

theorem Decoded.after (h : Decoded l msg base a s) {ok : Bool}
    (r : Routed l msg base a s t (next false ok))
    (status : s.regs.get .rax = (if ok then 0#64 else 10#64)) : AfterParse l msg base a t ok := by
  cases ok
  · exact ⟨r.toProgress,by rw [r.same];exact h.bad (by rw [status];decide)⟩
  · exact ⟨r.toProgress,by rw [r.same];exact h.good status⟩

theorem parse_paired (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (x : Decoded l msg base a s) (y : Decoded l msg base b t)
    (sig : wire l (memory a) = wire l (memory b)) :
    ∃ log u v, List.length log ≤ 2 ∧ LinkedReplay (profileWrapperFamily fast base) auth s log u ∧ LinkedReplay (profileWrapperFamily fast base) right t log v ∧
      AfterParse l msg base a u (parseOK l a) ∧ AfterParse l msg base b v (parseOK l a) := by
  have ok : parseOK l a = parseOK l b := by unfold parseOK;rw [sig]
  have ys := y.code
  rw [← ok] at ys
  obtain ⟨log,u,v,n,lft,rgt,i,j⟩ := route_paired p q false (parseOK l a)
    x.progress y.progress x.code ys
  exact ⟨log,u,v,n,lft,rgt,x.after i x.code,y.after j ys⟩

theorem Entry.parse (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (left : ParserSite fast (parserBase fast base) auth (launch fast a)) (rightSite : ParserSite fast (parserBase fast base) right (launch fast b))
    (same : a.regs.get .rsp = b.regs.get .rsp) (sig : wire l (memory a) = wire l (memory b)) :
    ∃ front body back sa sb u v, List.length front ≤ 19 ∧
      List.length body ≤ Crypto.BlsG2Uncompress.X86_64.instructionBound fast ∧
      List.length back ≤ 2 ∧
      LinkedReplay (profileWrapperFamily fast base) auth a front (launch fast a) ∧ LinkedReplay (profileWrapperFamily fast base) right b front (launch fast b) ∧
      ParseRun fast (parserBase fast base) auth (launch fast a) body sa ∧ ParseRun fast (parserBase fast base) right (launch fast b) body sb ∧
      LinkedReplay (profileWrapperFamily fast base) auth sa back u ∧ LinkedReplay (profileWrapperFamily fast base) right sb back v ∧
      AfterParse l msg base a u (parseOK l a) ∧ AfterParse l msg base b v (parseOK l a) := by
  obtain ⟨front,n,i,j⟩ := p.begin_pair q same
  obtain ⟨body,sa,sb,m,lft,rgt,x,y⟩ := p.decode_pair q left rightSite same sig
  obtain ⟨back,u,v,k,r,w,g,h⟩ := parse_paired p q x y sig
  exact ⟨front,body,back,sa,sb,u,v,n,m,k,i,j,lft,rgt,r,w,g,h⟩

#print axioms Decoded.code
#print axioms Decoded.after
#print axioms parse_paired
#print axioms Entry.parse

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
