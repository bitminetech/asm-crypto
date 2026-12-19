import Proofs.BlsHashToG2Point.ARMRetain
import Proofs.BlsCoreVerifyPoint.ARMParserSite

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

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

open Crypto.BlsG2Uncompress.ARM64

open Crypto.ARM64.Imported (observedAccessEvent)
open Crypto.Baseline (CallAccess)
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_mem)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

structure ParseRun (base : Address) (s : State) (e : List InstructionObservation) (t : State) : Prop where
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
  subst small
  have wireEq : inputBytes (ambientInvocation c).cpu = inputBytes c.cpu := inputBytes_view _ _
  have pointEq : pointBytes (ambientInvocation c).cpu (view (scope base c.cpu) t) = pointBytes c.cpu t := by
    simp only [pointBytes,BlsG2Double.readPoint,ambientInvocation,output,view_reg,view_mem,
      BlsFp6Neg.readFp2,readWords_view]
  refine ⟨⟨h.returned,h.stack,h.saved 2,h.saved 3,h.saved 4,h.saved 5,h.saved 6,h.live⟩,?_,?_⟩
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

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
