import Proofs.BlsFastVerify.ARMLaunch
import Proofs.BlsHashToG2Point.ARMInitial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsFastVerify.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}


structure Entry (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : State) : Prop where
  inputs : Space l (stack a) msg dst
  data : Contents l msg dst (memory a)
  regs : EntryRegs l msg base a
  aligned : a.spAligned = true
  frame : (a.sp - 96#64) &&& 15#64 = 0#64
  save : ∀ i : Fin 12, a.mem.canWrite (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  read : ∀ i : Fin 12, a.mem.canRead (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  output : a.mem.canWrite l.valid 8 = true
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → (imageAt base .wrapper).CodeLoaded s.mem

theorem Entry.capture (p : Entry l msg dst base a) : CaptureFacts a (start a) :=
  capture_effect a p.aligned p.frame p.save

theorem Entry.effect (p : Entry l msg dst base a) : Effect l (stack a) (memory a) (memory (start a)) :=
  saved_frame l p.inputs.room p.capture

def cleared (a : State) := updated (start a)

structure Cleared (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a s : State) : Prop where
  active : Active l msg (stack a) s
  pc : s.pc = base + BitVec.ofNat 64 CallSite.aggregate.start
  trail : Trail l (stack a) (memory (start a)) (memory s)
  zero : (memory s).read64 l.valid = 0

theorem Entry.clear (p : Entry l msg dst base a) : Cleared l msg base a (cleared a) := by
  obtain ⟨active,pos⟩ := p.regs.enter p.capture
  obtain ⟨next,pc,mem⟩ := active.write (base := base) pos
  refine ⟨next,pc,?_,?_⟩
  · unfold cleared
    rw [mem]
    exact Trail.clear p.inputs _
  · unfold cleared
    rw [mem]
    exact BlsPairingCheck.read_stored _ _ _

theorem Entry.after_clear (p : Entry l msg dst base a) :
    Effect l (stack a) (memory a) (memory (cleared a)) := p.effect.trans p.clear.trail.toEffect

#print axioms Entry.capture
#print axioms Entry.effect
#print axioms Entry.clear
#print axioms Entry.after_clear

end Crypto.BlsFastVerify.ARM64.Stages
