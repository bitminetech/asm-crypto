import Proofs.BlsCoreVerifyPoint.RISCVParser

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
open Crypto.BlsG2Uncompress.RISCV64

structure ParserSite (base : Addr) (s : CPU) where
  returnAligned : (s.reg 1#5).toNat % 2 = 0
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  separated : ∀ p, (scope base s).exclusive p → ¬(scope base s).shared p
  readInput : ∀ p, (callerInput s).Contains p → (proofView base s).mem.canRead p 1 = true
  readStack : ∀ p, (callerStack s).Contains p → (proofView base s).mem.canRead p 1 = true
  writeStack : ∀ p, (callerStack s).Contains p → (proofView base s).mem.canWrite p 1 = true
  output : OutputWritable (proofView base s)
  wrapper : WrapperImage base (proofView base s)
  aligned : base.toNat % 2 = 0
  one : OneLiteral base (proofView base s)
  layout : CallerLayout base (proofView base s)

def parser_call (p : Entry l msg dst base a)
    (h : Landing l msg (stack a) base .parse s)
    (u : ParserSite (parserBase base) s) : Invocation (parserBase base) := by
  have v := p.inputs.space
  have g := v.parse_output
  have i : callerInput s = l.sig := by
    change (⟨s.reg 10#5,96⟩ : Region) = l.sig
    rw [h.actual.1]
    rfl
  have o : callerOutput s = (⟨l.r,288⟩ : Region) := by
    change (⟨s.reg 11#5,288⟩ : Region) = _
    rw [h.actual.2]
  have f : callerStack s = stackRegion (stack a).child 1936 := by
    change stackRegion (s.reg 2#5) 1936 = _
    rw [h.sp]
  have cap : 1936 ≤ (stack a).depth := by change 1936 ≤ 3952;decide
  have room : 1936 ≤ (s.reg 2#5).toNat := by rw [h.sp];exact cap.trans (Stack.available v.room)
  have outStack : (callerStack s).Disjoint (callerOutput s) := by
    rw [f,o]
    exact v.outside cap (v.layout.inside .signature)
  have inStack : (callerStack s).Disjoint (callerInput s) := by
    rw [f,i]
    exact fun q hit => v.signature q ⟨Stack.child_in v.room cap q hit.1,hit.2⟩
  have mem : CallerMemory (proofView (parserBase base) s) := by
    refine ⟨room,u.stackAligned,?_,?_,?_,?_,inStack,outStack,?_,u.readInput,u.readStack,u.writeStack⟩
    · change (s.reg 10#5).toNat % 8 = 0
      rw [h.actual.1];exact v.layout.sigAligned
    · change (s.reg 11#5).toNat % 8 = 0
      rw [h.actual.2];exact g.2.1
    · change (callerInput s).Valid
      rw [i];exact v.layout.sig
    · change (callerOutput s).Valid
      rw [o];exact g.1
    · change (callerOutput s).Disjoint (callerInput s)
      rw [o,i];exact g.2.2
  exact ⟨s,h.pc,u.returnAligned,u.separated,mem,u.output,u.wrapper,u.aligned,u.one,u.layout⟩

theorem parser_cpu (p : Entry l msg dst base a)
    (h : Landing l msg (stack a) base .parse s)
    (u : ParserSite (parserBase base) s) : (parser_call p h u).cpu = s := rfl

#print axioms parser_cpu

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
