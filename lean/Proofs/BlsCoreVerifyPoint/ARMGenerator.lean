import Proofs.BlsCoreVerifyPoint.ARMPublish
import Proofs.BlsCoreVerifyPoint.ARMHashRoute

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

theorem generator_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (m : Materials l base a) (n : Materials l base b)
    (h : ToGenerator l msg base a s) (j : ToGenerator l msg base b t)
    (same : (a.sp) = (b.sp)) :
    ∃ e u v, List.length e ≤ 52 ∧ LinkedExecution (imageAt base) s e u ∧ LinkedExecution (imageAt base) t e v ∧
      Published l msg base a u ∧ Published l msg base b v := by
  obtain ⟨e,u,v,i,hx,hy,r,w⟩ := move_pair p q m n .generator h.progress j.progress same
  obtain ⟨f,u',v',k,lft,rgt,x,y⟩ := move_pair p q m n .one r.progress w.progress same
  have left := Progress.header_path p x.progress
  have right := Progress.header_path q y.progress
  have eq : stack a = stack b := by simp only [stack,same]
  rw [eq] at left
  have len : (Wrapper.writeEvents true (base + BitVec.ofNat 64 (writeOffset true)) (stack b).body l.work.base).length = 2 := rfl
  exact ⟨_,_,_,by rw [List.length_append,List.length_append,len];omega,
    hx.append (lft.append left),hy.append (rgt.append right),h.publish p m r x,j.publish q n w y⟩

#print axioms generator_pair

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
