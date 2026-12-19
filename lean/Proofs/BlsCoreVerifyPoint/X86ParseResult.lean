import Proofs.BlsCoreVerifyPoint.X86ParseNative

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

open Crypto.BlsG2Uncompress.X86_64 (callerEncoded CallerPublic)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

variable {e : List Event}

theorem ParseRun.child (run : ParseRun fast (parserBase fast base) auth s e t)
    (h : Landing l msg (stack a) fast base .parse s) :
    Child (stack a) 1728 (l.slot .signature) (memory s) (memory t) := by
  refine ⟨by change 1728 ≤ 3688;decide,byte_retained _ _,?_⟩
  intro p notFrame notPoint
  have f : ¬(stackRegion (s.regs.get .rsp) 1728).Contains p := by rw [h.sp];exact notFrame
  have g : ¬(⟨s.regs.get .rsi,288⟩ : Region).Contains p := by rw [h.actual.2];exact notPoint
  change some (none,t.mem.read p) = some (none,s.mem.read p)
  rw [run.frame p (fun x => x.elim f g)]

structure Decoded (l : Layout) (msg : Input l.hash l.msg) (base : Val) (a s : Cpu) : Prop where
  active : Active l msg (stack a) s
  pc : s.rip = base + BitVec.ofNat 64 (Wrapper.statusOffset false)
  trail : Trail l (stack a) (memory (start a)) (memory s)
  status : s.regs.get .rax = BlsG2Uncompress.status (wire l (memory a))
  good : s.regs.get .rax = 0 → Parsed l (wire l (memory a)) (memory s)
  bad : s.regs.get .rax ≠ 0 → Result l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)

theorem Entry.decoded (p : Entry l msg dst base fast auth a)
    (run : ParseRun fast (parserBase fast base) auth (launch fast a) e t) (answer : ParseAnswer (launch fast a) t) :
    Decoded l msg base a t := by
  obtain ⟨h,trail,zero⟩ := p.launched
  have f := run.child h
  have status := answer.status
  rw [p.parser_input] at status
  have coord : ∀ q, BlsG2Uncompress.reference (wire l (memory a)) = some q →
      BlsG2Double.readPoint (memory t) l.r = q := by
    intro q ok
    have pt := answer.point q (by rw [p.parser_input];exact ok)
    change BlsG2Double.readPoint (memory t) ((launch fast a).regs.get .rsi) = q at pt
    rw [h.actual.2] at pt
    exact pt
  obtain ⟨act,pc⟩ := h.resume answer.returned
  obtain ⟨step,good,bad⟩ := parser_decision (a := BlsG1Double.readPoint (memory a) l.point)
    p.inputs.space (by change 16 ≤ 72;decide) f zero status coord
  exact ⟨act,pc,trail.trans step,status,good,bad⟩

theorem Entry.decode_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (left : ParserSite fast (parserBase fast base) auth (launch fast a)) (rightSite : ParserSite fast (parserBase fast base) right (launch fast b))
    (same : a.regs.get .rsp = b.regs.get .rsp) (sig : wire l (memory a) = wire l (memory b)) :
    ∃ log u v, log.length ≤ Crypto.BlsG2Uncompress.X86_64.instructionBound fast ∧
      ParseRun fast (parserBase fast base) auth (launch fast a) log u ∧ ParseRun fast (parserBase fast base) right (launch fast b) log v ∧
      Decoded l msg base a u ∧ Decoded l msg base b v := by
  obtain ⟨_,u,v,bound,lft,rgt,x,y⟩ := parser_native
    (parser_call p p.launched.1 left) (parser_call q q.launched.1 rightSite)
    (p.parser_public q same sig)
  exact ⟨_,u,v,bound,lft,rgt,p.decoded lft x,q.decoded rgt y⟩

#print axioms ParseRun.child
#print axioms Entry.decoded
#print axioms Entry.decode_pair

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
