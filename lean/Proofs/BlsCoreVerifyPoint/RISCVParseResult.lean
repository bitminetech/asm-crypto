import Proofs.BlsCoreVerifyPoint.RISCVParseNative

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

open Crypto.BlsG2Uncompress.RISCV64 (callerBytes PairedInput)

open Crypto.HMACSHA256 (stackRegion)

variable {e : List (List Access)}

theorem ParseRun.child (run : ParseRun (parserBase base) s e t)
    (h : Landing l msg (stack a) base .parse s) :
    Child (stack a) 1936 (l.slot .signature) (memory s) (memory t) := by
  refine ⟨by change 1936 ≤ 3952;decide,⟨run.stable.permissions,run.stable.keeps_read⟩,?_⟩
  intro p notFrame notPoint
  have f : ¬(stackRegion (s.reg 2#5) 1936).Contains p := by rw [h.sp];exact notFrame
  have g : ¬(⟨s.reg 11#5,288⟩ : Region).Contains p := by rw [h.actual.2];exact notPoint
  exact run.frame p (fun x => x.elim f g)

structure Decoded (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a s : CPU) : Prop where
  active : Active l msg (stack a) s
  pc : s.pc = base + BitVec.ofNat 64 (Wrapper.statusOffset false)
  trail : Trail l (stack a) (memory (start a)) (memory s)
  status : s.reg 10#5 = BlsG2Uncompress.status (wire l (memory a))
  good : s.reg 10#5 = 0 → Parsed l (wire l (memory a)) (memory s)
  bad : s.reg 10#5 ≠ 0 → Result l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)

theorem Entry.decoded (p : Entry l msg dst base a)
    (run : ParseRun (parserBase base) (launch base a) e t) (answer : ParseAnswer (launch base a) t) :
    Decoded l msg base a t := by
  obtain ⟨h,trail,zero⟩ := p.launched
  have f := run.child h
  have status := answer.status
  rw [p.parser_input] at status
  have coord : ∀ q, BlsG2Uncompress.reference (wire l (memory a)) = some q →
      BlsG2Double.readPoint (memory t) l.r = q := by
    intro q ok
    have pt := answer.point q (by rw [p.parser_input];exact ok)
    change BlsG2Double.readPoint (memory t) ((launch base a).reg 11#5) = q at pt
    rw [h.actual.2] at pt
    exact pt
  obtain ⟨act,pc⟩ := h.resume answer.returned
  obtain ⟨step,good,bad⟩ := parser_decision (a := BlsG1Double.readPoint (memory a) l.point)
    p.inputs.space (by change 16 ≤ 128;decide) f zero status coord
  exact ⟨act,pc,trail.trans step,status,good,bad⟩

theorem Entry.decode_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (left : ParserSite (parserBase base) (launch base a)) (rightSite : ParserSite (parserBase base) (launch base b))
    (same : a.reg 2#5 = b.reg 2#5) (sig : wire l (memory a) = wire l (memory b)) :
    ∃ log u v, log.length ≤ Crypto.BlsG2Uncompress.RISCV64.instructionBound ∧
      ParseRun (parserBase base) (launch base a) log u ∧ ParseRun (parserBase base) (launch base b) log v ∧
      Decoded l msg base a u ∧ Decoded l msg base b v := by
  obtain ⟨_,u,v,bound,lft,rgt,x,y⟩ := parser_native
    (parser_call p p.launched.1 left) (parser_call q q.launched.1 rightSite)
    (p.parser_public q same sig)
  exact ⟨_,u,v,bound,lft,rgt,p.decoded lft x,q.decoded rgt y⟩

#print axioms ParseRun.child
#print axioms Entry.decoded
#print axioms Entry.decode_pair

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
