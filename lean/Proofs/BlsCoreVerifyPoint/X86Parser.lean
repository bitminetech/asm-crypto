import Proofs.BlsCoreVerifyPoint.Wire
import Proofs.BlsG2Uncompress.X86ImageEqual
import Proofs.BlsCoreVerifyPoint.X86Front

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

def parserBase (fast : Bool) (base : Val) :=
  CallSite.parse.target fast base

theorem Entry.parser_input (p : Entry l msg dst base fast auth a) :
    callerEncoded (launch fast a) = wire l (memory a) := by
  have f := p.effect.trans p.launched.2.1.toEffect
  have arg : (launch fast a).regs.get .rdi = l.signature := p.launched.1.actual.1
  change BlsG2Uncompress.ARM64.readMemoryBytes (memory (launch fast a)) ((launch fast a).regs.get .rdi) = _
  rw [arg]
  exact f.wire_eq p.inputs.space

theorem Entry.parser_public (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (same : a.regs.get .rsp = b.regs.get .rsp) (sig : wire l (memory a) = wire l (memory b)) :
    CallerPublic (launch fast a) (launch fast b) := by
  have x := p.launched.1
  have y := q.launched.1
  have st : stack a = stack b := by unfold stack;rw [same]
  have bytes := p.parser_input.trans (sig.trans q.parser_input.symm)
  exact ⟨x.sp.trans (by rw [st,← y.sp]),x.actual.1.trans y.actual.1.symm,
    x.actual.2.trans y.actual.2.symm,bytes⟩

structure ReturnedTo (s t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  key : t.regs.get .rbx = s.regs.get .rbx
  message : t.regs.get .rbp = s.regs.get .rbp
  signature : t.regs.get .r12 = s.regs.get .r12
  work : t.regs.get .r13 = s.regs.get .r13
  output : t.regs.get .r14 = s.regs.get .r14
  live : t.ms = none

theorem Landing.resume {site : CallSite} (h : Landing l msg (stack a) fast base site s)
    (r : ReturnedTo s t) :
    Active l msg (stack a) t ∧ t.rip = base + BitVec.ofNat 64 (site.offset + 5) := by
  refine ⟨⟨?_,r.key.trans h.key,r.message.trans h.message,r.signature.trans h.signature,
    r.work.trans h.work,r.output.trans h.output,r.live⟩,r.pc.trans h.link⟩
  rw [r.stack,h.sp]
  simp [Stack.child,Stack.body,stack]; bv_omega

#print axioms Entry.parser_input
#print axioms Entry.parser_public
#print axioms Landing.resume

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
