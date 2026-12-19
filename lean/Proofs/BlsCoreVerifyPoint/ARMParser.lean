import Proofs.BlsCoreVerifyPoint.Wire
import Proofs.BlsG2Uncompress.ARMImageEqual
import Proofs.BlsCoreVerifyPoint.ARMFront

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

def parserBase (base : Address) :=
  base + BitVec.ofInt 64 CallSite.parse.delta

theorem Entry.parser_input (p : Entry l msg dst base a) :
    inputBytes (launch a) = wire l (memory a) := by
  have f := p.effect.trans p.launched.2.1.toEffect
  have arg : (launch a).readReg64 .x0 = l.signature := p.launched.1.actual.1
  change BlsG2Uncompress.ARM64.readMemoryBytes (memory (launch a)) ((launch a).readReg64 .x0) = _
  rw [arg]
  exact f.wire_eq p.inputs.space

theorem Entry.parser_public (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (same : a.sp = b.sp) (sig : wire l (memory a) = wire l (memory b)) :
    SamePublic (launch a) (launch b) := by
  have x := p.launched.1
  have y := q.launched.1
  have st : stack a = stack b := by unfold stack;rw [same]
  have bytes := p.parser_input.trans (sig.trans q.parser_input.symm)
  exact ⟨x.sp.trans (by rw [st,← y.sp]),x.actual.1.trans y.actual.1.symm,
    x.actual.2.trans y.actual.2.symm,x.link.trans y.link.symm,bytes⟩

structure ReturnedTo (s t : State) : Prop where
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  key : t.readReg64 .x19 = s.readReg64 .x19
  message : t.readReg64 .x20 = s.readReg64 .x20
  signature : t.readReg64 .x21 = s.readReg64 .x21
  work : t.readReg64 .x22 = s.readReg64 .x22
  output : t.readReg64 .x23 = s.readReg64 .x23
  live : t.status = .Running

theorem Landing.resume {site : CallSite} (h : Landing l msg (stack a) base site s)
    (r : ReturnedTo s t) :
    Active l msg (stack a) t ∧ t.pc = base + BitVec.ofNat 64 (site.offset + 4) := by
  refine ⟨⟨?_,r.key.trans h.key,r.message.trans h.message,r.signature.trans h.signature,
    r.work.trans h.work,r.output.trans h.output,r.live⟩,r.pc.trans h.link⟩
  rw [r.stack,h.sp]
  simp [Stack.child,Stack.body,stack]

#print axioms Entry.parser_input
#print axioms Entry.parser_public
#print axioms Landing.resume

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
