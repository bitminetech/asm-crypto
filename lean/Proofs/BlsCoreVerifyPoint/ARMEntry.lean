import Proofs.BlsCoreVerifyPoint.ARMLaunch
import Proofs.BlsHashToG2Point.ARMInitial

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


structure Entry (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : State) : Prop where
  inputs : Arguments l (stack a) msg dst
  data : Contents l msg dst (memory a)
  regs : EntryRegs l msg base a
  valid : BlsG1Neg.Valid (BlsG1Double.readPoint (memory a) l.point)
  literal : dst.region.base = base + BitVec.ofInt 64 arm64DstDelta
  aligned : a.spAligned = true
  frame : (a.sp - 96#64) &&& 15#64 = 0#64
  save : ∀ i : Fin 12, a.mem.canWrite (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  read : ∀ i : Fin 12, a.mem.canRead (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  output : a.mem.canWrite l.valid 8 = true
  header : a.mem.canWrite l.work.base 8 = true
  test : a.mem.canRead (stack a).body 8 = true
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → (imageAt base .wrapper).CodeLoaded s.mem

theorem Entry.capture (p : Entry l msg dst base a) : CaptureFacts a (start a) :=
  capture_effect a p.aligned p.frame p.save

theorem Entry.effect (p : Entry l msg dst base a) : Effect l (stack a) (memory a) (memory (start a)) :=
  saved_frame p.inputs.space p.capture

def cleared (a : State) := updated false (start a)

structure Cleared (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a s : State) : Prop where
  active : Active l msg (stack a) s
  pc : s.pc = base + BitVec.ofNat 64 CallSite.parse.start
  trail : Trail l (stack a) (memory (start a)) (memory s)
  zero : (memory s).read64 l.valid = 0

theorem Entry.clear (p : Entry l msg dst base a) : Cleared l msg base a (cleared a) := by
  obtain ⟨active,pos⟩ := p.regs.enter p.capture
  obtain ⟨next,pc,mem⟩ := active.write (base := base) false pos
  refine ⟨next,pc,?_,?_⟩
  · unfold cleared
    rw [mem]
    exact Trail.clear p.inputs.space (by change 16 ≤ 112;decide) _
  · unfold cleared
    rw [mem]
    exact BlsPairingCheck.read_stored _ _ _

theorem Entry.after_clear (p : Entry l msg dst base a) :
    Effect l (stack a) (memory a) (memory (cleared a)) := p.effect.trans p.clear.trail.toEffect

#print axioms Entry.capture
#print axioms Entry.effect
#print axioms Entry.clear
#print axioms Entry.after_clear

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
