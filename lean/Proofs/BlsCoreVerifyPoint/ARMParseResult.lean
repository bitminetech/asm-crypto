import Proofs.BlsCoreVerifyPoint.ARMParseNative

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

open Crypto.BlsG2Uncompress.ARM64 (inputBytes SamePublic)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

variable {e : List InstructionObservation}

theorem ParseRun.child (run : ParseRun (parserBase base) s e t)
    (h : Landing l msg (stack a) base .parse s) :
    Child (stack a) 1824 (l.slot .signature) (memory s) (memory t) := by
  refine ⟨by change 1824 ≤ 3856;decide,linked_retained run.run,?_⟩
  intro p notFrame notPoint
  have f : ¬(stackRegion (s.sp) 1824).Contains p := by rw [h.sp];exact notFrame
  have g : ¬(⟨s.readReg64 .x1,288⟩ : Region).Contains p := by rw [h.actual.2];exact notPoint
  exact run.frame p (fun x => x.elim g f)

structure Decoded (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a s : State) : Prop where
  active : Active l msg (stack a) s
  pc : s.pc = base + BitVec.ofNat 64 (Wrapper.statusOffset false)
  trail : Trail l (stack a) (memory (start a)) (memory s)
  status : s.readReg64 .x0 = BlsG2Uncompress.status (wire l (memory a))
  good : s.readReg64 .x0 = 0 → Parsed l (wire l (memory a)) (memory s)
  bad : s.readReg64 .x0 ≠ 0 → Result l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)

theorem Entry.decoded (p : Entry l msg dst base a)
    (run : ParseRun (parserBase base) (launch a) e t) (answer : ParseAnswer (launch a) t) :
    Decoded l msg base a t := by
  obtain ⟨h,trail,zero⟩ := p.launched
  have f := run.child h
  have status := answer.status
  rw [p.parser_input] at status
  have coord : ∀ q, BlsG2Uncompress.reference (wire l (memory a)) = some q →
      BlsG2Double.readPoint (memory t) l.r = q := by
    intro q ok
    have pt := answer.point q (by rw [p.parser_input];exact ok)
    change BlsG2Double.readPoint (memory t) ((launch a).readReg64 .x1) = q at pt
    rw [h.actual.2] at pt
    exact pt
  obtain ⟨act,pc⟩ := h.resume answer.returned
  obtain ⟨step,good,bad⟩ := parser_decision (a := BlsG1Double.readPoint (memory a) l.point)
    p.inputs.space (by change 16 ≤ 112;decide) f zero status coord
  exact ⟨act,pc,trail.trans step,status,good,bad⟩

theorem Entry.decode_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (left : ParserSite (parserBase base) (launch a)) (rightSite : ParserSite (parserBase base) (launch b))
    (same : a.sp = b.sp) (sig : wire l (memory a) = wire l (memory b)) :
    ∃ log u v, log.length ≤ Crypto.BlsG2Uncompress.ARM64.pairedBound ∧
      ParseRun (parserBase base) (launch a) log u ∧ ParseRun (parserBase base) (launch b) log v ∧
      Decoded l msg base a u ∧ Decoded l msg base b v := by
  obtain ⟨_,u,v,bound,lft,rgt,x,y⟩ := parser_native
    (parser_call p p.launched.1 left) (parser_call q q.launched.1 rightSite)
    (p.parser_public q same sig)
  exact ⟨_,u,v,bound,lft,rgt,p.decoded lft x,q.decoded rgt y⟩

#print axioms ParseRun.child
#print axioms Entry.decoded
#print axioms Entry.decode_pair

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
