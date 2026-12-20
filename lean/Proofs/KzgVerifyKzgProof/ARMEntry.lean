import Proofs.KzgVerifyKzgProof.Header
import Proofs.KzgVerifyKzgProof.ARMGateReplay
import Proofs.KzgVerifyKzgProof.ARMSaved
import Proofs.BlsHashToG2Point.ARMInitial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyKzgProof.Image

variable {b : State}

structure Entry (l : Layout) (v : Input)
    (base : Address) (a : State) : Prop where
  inputs : Space l v (stack a)
  stackAligned : (stack a).sp.toNat % 8 = 0
  data : Contents l v (memory a)
  headerRead : a.mem.canRead l.work 8 = true
  regs : EntryRegs l base a
  aligned : a.spAligned = true
  frame : (a.sp - 96#64) &&& 15#64 = 0#64
  save : ∀ i : Fin 12, a.mem.canWrite (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  read : ∀ i : Fin 12, a.mem.canRead (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  image : ∀ s, Effect l v (stack a) (memory a) (memory s) → (imageAt base .wrapper).CodeLoaded s.mem

theorem Entry.capture (p : Entry l v base a) : CaptureFacts a (start a) :=
  capture_effect a p.aligned p.frame p.save

theorem Entry.effect (p : Entry l v base a) : Trail l v (stack a) (memory a) (memory (start a)) :=
  saved_frame p.inputs p.capture

open Wrapper (moved)

def prepared (a : State) := moved (start a)
def testedA (a : State) := firstTest (prepared a)

variable (p : Entry l v base a)
include p
attribute [local irreducible] start

theorem Entry.prepared_pc : (prepared a).pc = base + 56#64 := by
  change (start a).pc + 28#64 = _
  rw [p.capture.pc,p.regs.pc,BitVec.add_assoc]
  rfl

theorem Entry.contents : Data l v (memory (prepared a)) :=
  p.effect.data p.inputs p.data.data

theorem Entry.settings : (prepared a).readReg64 .x19 = l.settings := by
  exact p.capture.settings.trans p.regs.settings

theorem Entry.commitment : (prepared a).readReg64 .x20 = l.commitment := by
  exact p.capture.commitment.trans p.regs.commitment

theorem Entry.z : (prepared a).readReg64 .x21 = l.z := by
  exact p.capture.z.trans p.regs.z

theorem Entry.y : (prepared a).readReg64 .x22 = l.y := by
  exact p.capture.y.trans p.regs.y

theorem Entry.proof : (prepared a).readReg64 .x23 = l.proof := by
  exact p.capture.proof.trans p.regs.proof

theorem Entry.scratch : (prepared a).readReg64 .x24 = l.work := by
  exact p.capture.scratch.trans p.regs.scratch

theorem Entry.valid : (prepared a).readReg64 .x25 = l.valid := by
  exact p.capture.valid.trans p.regs.valid

theorem Entry.capacity : (firstCount (prepared a)).toNat = v.capacity := by
  unfold firstCount
  rw [p.scratch]
  exact p.effect.capacity p.inputs p.data

theorem Entry.first_pc : (testedA a).pc = base +
    (if required ≤ v.capacity then 76#64 else 196#64) := by
  have h := p.capacity
  simp only [testedA,firstTest,h,p.prepared_pc,required,BitVec.add_assoc]
  split <;> rfl

#print axioms Entry.capture
#print axioms Entry.effect
#print axioms Entry.prepared_pc
#print axioms Entry.contents
#print axioms Entry.settings
#print axioms Entry.commitment
#print axioms Entry.z
#print axioms Entry.y
#print axioms Entry.proof
#print axioms Entry.scratch
#print axioms Entry.valid
#print axioms Entry.capacity
#print axioms Entry.first_pc

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
