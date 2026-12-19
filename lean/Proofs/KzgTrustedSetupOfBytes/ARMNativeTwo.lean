import Proofs.BlsHashToG2Point.ARMRetain
import Proofs.BlsCoreVerifyPoint.ARMParserSite

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages.G2

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {a s t : State} {base : Crypto.Baseline.Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open EthLib.Cryptography.Bls.Signatures (DST)

variable {b : State}

open Crypto.BlsG2Uncompress.ARM64 (inputBytes SamePublic)

open Crypto.BlsG2Uncompress.ARM64

open Crypto.ARM64.Imported (observedAccessEvent)
open Crypto.Baseline (CallAccess)
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_mem)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

structure ReturnedTo (s t : State) : Prop where
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  key : t.readReg64 .x19 = s.readReg64 .x19
  message : t.readReg64 .x20 = s.readReg64 .x20
  signature : t.readReg64 .x21 = s.readReg64 .x21
  work : t.readReg64 .x22 = s.readReg64 .x22
  output : t.readReg64 .x23 = s.readReg64 .x23
  index : t.readReg64 .x24 = s.readReg64 .x24
  offset : t.readReg64 .x25 = s.readReg64 .x25
  live : t.status = .Running

structure ParseRun (base : Crypto.Baseline.Address) (s : State) (e : List InstructionObservation) (t : State) : Prop where
  run : LinkedExecution (BlsG2Uncompress.ARM64.imageAt base) s e t
  owned : ∀ x ∈ e, CallAccess (scope base s) (observedAccessEvent x)
  frame : ∀ p, ¬(scope base s).exclusive p → t.mem.cells p = s.mem.cells p

structure ParseAnswer (s t : State) : Prop where
  returned : ReturnedTo s t
  status : t.readReg64 .x0 = BlsG2Uncompress.status (inputBytes s)
  point : ∀ p, BlsG2Uncompress.reference (inputBytes s) = some p → pointBytes s t = p

theorem parse_answer (c : AmbientInvocation base) {small : State}
    (h : SerialResult (ambientInvocation c) small) (seen : small = view (scope base c.cpu) t) :
    ParseAnswer c.cpu t := by
  rw [seen] at h
  have wireEq : inputBytes (ambientInvocation c).cpu = inputBytes c.cpu := inputBytes_view _ _
  have pointEq : pointBytes (ambientInvocation c).cpu (view (scope base c.cpu) t) = pointBytes c.cpu t := by
    simp only [pointBytes,BlsG2Double.readPoint,ambientInvocation,output,view_reg,view_mem,
      BlsFp6Neg.readFp2,readWords_view]
  refine ⟨⟨h.returned,h.stack,h.saved 2,h.saved 3,h.saved 4,h.saved 5,h.saved 6,h.saved 7,h.saved 8,h.live⟩,?_,?_⟩
  · exact h.status.trans (congrArg BlsG2Uncompress.status wireEq)
  · exact fun p good => pointEq.symm.trans (h.resultPoint p (by rw [wireEq];exact good))

theorem parser_native (x y : ImageInvocation base) (same : SamePublic x.cpu y.cpu) :
    ∃ e u v, e.length ≤ pairedBound ∧ ParseRun base x.cpu e u ∧ ParseRun base y.cpu e v ∧
      ParseAnswer x.cpu u ∧ ParseAnswer y.cpu v := by
  obtain ⟨_,_,_,_,_,n,l,r,_,_,sa,sb,a,b,oa,ob,fa,fb⟩ :=
    ambient_pair_paths x.toAmbient y.toAmbient same
  exact ⟨_,_,_,n,⟨l,oa,fa⟩,⟨r,ob,fb⟩,parse_answer _ a sa,parse_answer _ b sb⟩

#print axioms parse_answer
#print axioms parser_native

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages.G2
