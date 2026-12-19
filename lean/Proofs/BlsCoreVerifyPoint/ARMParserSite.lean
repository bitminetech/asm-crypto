import Proofs.BlsCoreVerifyPoint.ARMParser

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
open Crypto.BlsG2Uncompress.ARM64

structure ParserSite (base : Address) (s : State) : Prop where
  pc : base.toNat % 4 = 0
  stack : s.spAligned = true
  link : (s.readReg64 .lr).toNat % 4 = 0
  validCode : ∀ i, (codeArea base i).Valid
  validLiteral : ∀ i, (literalArea base i).Valid
  alignedLiteral : ∀ i, (literalArea base i).base.toNat % 8 = 0
  separated : ∀ p, (scope base s).exclusive p → (scope base s).shared p → False
  loaded : ∀ i, (BlsG2Uncompress.ARM64.imageAt base i).CodeLoaded s.mem
  readInput : ∀ p, (input s).Contains p → s.mem.canRead p 1 = true
  writeOutput : ∀ p, (output s).Contains p → s.mem.canWrite p 1 = true
  readFrame : ∀ p, (frame s).Contains p → s.mem.canRead p 1 = true
  writeFrame : ∀ p, (frame s).Contains p → s.mem.canWrite p 1 = true
  readLiteral : ∀ i p, (literalArea base i).Contains p → s.mem.canRead p 1 = true
  literals : ImageLiterals base s.mem

def parser_call (p : Entry l msg dst base a)
    (h : Landing l msg (stack a) base .parse s)
    (u : ParserSite (parserBase base) s) : ImageInvocation (parserBase base) := by
  have v := p.inputs.space
  have g := v.parse_output
  have i : input s = l.sig := by
    change (⟨s.readReg64 .x0,96⟩ : Region) = l.sig
    rw [h.actual.1]
    rfl
  have o : output s = (⟨l.r,288⟩ : Region) := by
    change (⟨s.readReg64 .x1,288⟩ : Region) = _
    rw [h.actual.2]
  have f : frame s = stackRegion (stack a).child 1824 := by
    change stackRegion (s.sp) 1824 = _
    rw [h.sp]
  have cap : 1824 ≤ (stack a).depth := by change 1824 ≤ 3856;decide
  have room : 1824 ≤ (s.sp).toNat := by rw [h.sp];exact cap.trans (Stack.available v.room)
  have outStack : (frame s).Disjoint (output s) := by
    rw [f,o]
    exact v.outside cap (v.layout.inside .signature)
  exact ⟨s,h.pc,h.live,u.pc,u.stack,u.link,by rw [i];exact v.layout.sigAligned,
    by rw [o];exact g.2.1,room,by rw [i];exact v.layout.sig,by rw [o];exact g.1,
    u.validCode,u.validLiteral,u.alignedLiteral,outStack,u.separated,u.loaded,u.readInput,
    u.writeOutput,u.readFrame,u.writeFrame,u.readLiteral,u.literals⟩

theorem parser_cpu (p : Entry l msg dst base a)
    (h : Landing l msg (stack a) base .parse s)
    (u : ParserSite (parserBase base) s) : (parser_call p h u).cpu = s := rfl

#print axioms parser_cpu

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
