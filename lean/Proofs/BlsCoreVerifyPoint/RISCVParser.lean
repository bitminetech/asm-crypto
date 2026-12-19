import Proofs.BlsCoreVerifyPoint.Wire
import Proofs.BlsG2Uncompress.RISCVImageEqual
import Proofs.BlsCoreVerifyPoint.RISCVFront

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

def parserBase (base : Addr) :=
  base + BitVec.ofInt 64 CallSite.parse.delta

theorem Entry.parser_input (p : Entry l msg dst base a) :
    callerBytes (launch base a) = wire l (memory a) := by
  have f := p.effect.trans p.launched.2.1.toEffect
  have arg : (launch base a).reg 10#5 = l.signature := p.launched.1.actual.1
  change BlsG2Uncompress.ARM64.readMemoryBytes (memory (launch base a)) ((launch base a).reg 10#5) = _
  rw [arg]
  exact f.wire_eq p.inputs.space

theorem Entry.parser_public (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (same : a.reg 2#5 = b.reg 2#5) (sig : wire l (memory a) = wire l (memory b)) :
    PairedInput (launch base a) (launch base b) := by
  have x := p.launched.1
  have y := q.launched.1
  have st : stack a = stack b := by unfold stack;rw [same]
  have bytes := p.parser_input.trans (sig.trans q.parser_input.symm)
  have together (u v : CPU) (pos : u.pc = v.pc) (sp : u.reg 2#5 = v.reg 2#5)
      (arg : u.reg 10#5 = v.reg 10#5) (out : u.reg 11#5 = v.reg 11#5)
      (wire : callerBytes u = callerBytes v) : PairedInput u v := by
    refine ⟨⟨pos,?_⟩,wire⟩
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero u).trans (Crypto.RISCV64.reg_zero v).symm
    · exact sp
    · exact arg
    · exact out
  exact together _ _ (x.pc.trans y.pc.symm) (x.sp.trans (st ▸ y.sp.symm))
    (x.actual.1.trans y.actual.1.symm) (x.actual.2.trans y.actual.2.symm) bytes

structure ReturnedTo (s t : CPU) : Prop where
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  key : t.reg 9#5 = s.reg 9#5
  message : t.reg 18#5 = s.reg 18#5
  signature : t.reg 19#5 = s.reg 19#5
  work : t.reg 20#5 = s.reg 20#5
  output : t.reg 21#5 = s.reg 21#5

theorem Landing.resume {site : CallSite} (h : Landing l msg (stack a) base site s)
    (r : ReturnedTo s t) :
    Active l msg (stack a) t ∧ t.pc = base + BitVec.ofNat 64 (site.offset + 4) := by
  refine ⟨⟨?_,r.key.trans h.key,r.message.trans h.message,r.signature.trans h.signature,
    r.work.trans h.work,r.output.trans h.output⟩,r.pc.trans h.link⟩
  rw [r.stack,h.sp]
  simp [Stack.child,Stack.body,stack]

#print axioms Entry.parser_input
#print axioms Entry.parser_public
#print axioms Landing.resume

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
