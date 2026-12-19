import Proofs.BlsEthFastAggregateVerify.X86EmptyRun

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}


open Empty
open Crypto.BlsCoreVerify (wire)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)
attribute [local irreducible] start checked screen finished

theorem Entry.published (p : Entry l msg dst base fast auth a) (fit : l.fits) (z : l.keys.count = 0) :
    memory (finished a) =
      (memory (screen a)).write64 l.output (infinityVerdict l (stack a) (memory (screen a))) := by
  have h := Empty.result _ p.screen_regs.live (p.target fit z)
  have eq := (publish_effect _ h.live).2.2.2
  rw [h.memory,h.output,p.screen_regs.output] at eq
  simp only [h.zf,p.screen_regs.signature] at eq
  unfold finished
  exact eq

theorem Entry.empty_ready (p : Entry l msg dst base fast auth a) (fit : l.fits) (z : l.keys.count = 0) :
    Ready l base .empty a (finished a) := by
  have h := Empty.result _ p.screen_regs.live (p.target fit z)
  obtain ⟨pc,live,sp,_⟩ := publish_effect _ h.live
  refine ⟨?_,?_,?_,?_,by unfold finished;exact live⟩
  · rw [finished,pc,h.pc,p.empty_pc fit z,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · unfold finished
    exact sp.trans (h.stack.trans p.screen_stack)
  · rw [p.published fit z]
    have keep : memory (start a) = memory (screen a) := by unfold screen checked; rfl
    rw [keep]
    exact fun t hit => BlsPairingCheck.outside_store _ _ p.inputs.valid.output t
      (fun h => p.inputs.out t ⟨Stack.local_in p.inputs.room t hit,h⟩)
  · rw [p.published fit z]
    exact p.frame_screen.empty p.inputs fit z

theorem Entry.empty_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (fit : l.fits) (z : l.keys.count = 0)
    (same : wire (l.child.core (stack a)) (memory a) = wire (l.child.core (stack b)) (memory b)) :
    ∃ e, List.length e ≤ 22 ∧ LinkedReplay (family fast base) auth (screen a) e (finished a) ∧
      LinkedReplay (family fast base) right (screen b) e (finished b) := by
  have eq := (p.frame_screen.wire_eq p.inputs).trans (same.trans (q.frame_screen.wire_eq q.inputs).symm)
  have hit : readMemoryBytes (memory (screen a)) l.signature = readMemoryBytes (memory (screen b)) l.signature := eq
  have firstEq : first (screen a) = first (screen b) := by
    rw [first,first,p.screen_regs.signature,q.screen_regs.signature]
    have atZero := congrArg (fun w : BlsG2Uncompress.Input => w[0].toBitVec) hit
    simpa [memory,readMemoryBytes] using atZero
  refine ⟨_,?_,p.empty_run fit z,by rw [firstEq]; exact q.empty_run fit z⟩
  unfold emptyLog
  split
  · exact Nat.le_refl 22
  · exact (by decide : 5 ≤ 22)

#print axioms Entry.published
#print axioms Entry.empty_ready
#print axioms Entry.empty_pair

end Crypto.BlsEthFastAggregateVerify.X86_64.Stages
