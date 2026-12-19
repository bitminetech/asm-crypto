import Proofs.BlsCoreVerifyPoint.ARMExit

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

open Crypto.BlsG1Neg.ARM64 (WordGrants pairEventsSeries)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

variable {fast : Bool}

theorem close_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (h : AtExit l msg base a s) (j : AtExit l msg base b t)
    (fixed : Fixed fast a s) (other : Fixed fast b t)
    (link : a.readReg64 .lr = b.readReg64 .lr)
    (same : a.sp = b.sp) :
    ∃ e, List.length e = 8 ∧
      LinkedExecution (imageAt base) s e (returned s) ∧ LinkedExecution (imageAt base) t e (returned t) ∧
      Outcome l fast a (returned s) ∧ Outcome l fast b (returned t) := by
  have x := h.restore p fixed
  have y := j.restore q other
  have i := h.1.effect p
  have k := j.1.effect q
  have eq : s.sp = t.sp := by
    rw [h.1.regs.stack,j.1.regs.stack]
    simp only [stack,Stack.body,same]
  have left := Wrapper.release x h.1.pc (p.image _ i)
  have right := Wrapper.release y j.1.pc (q.image _ k)
  rw [h.1.pc.trans j.1.pc.symm,eq,link] at left
  exact ⟨_,rfl,left,right,h.outcome p x,j.outcome q y⟩

#print axioms close_pair

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
