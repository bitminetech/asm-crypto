import Proofs.KzgTrustedSetupOfBytes.ARMMoves
import Proofs.KzgTrustedSetupOfBytes.ARMSaved
import Proofs.BlsHashToG2Point.ARMInitial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout v} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : State}

structure Entry {v : Input} (l : Layout v)
    (base : Address) (a : State) : Prop where
  inputs : Space l (stack a)
  stackAligned : (stack a).sp.toNat % 8 = 0
  data : Contents l (memory a)
  lagrangeRead : a.mem.canRead (l.lagrange.area.base+16#64) 8 = true
  monomialRead : a.mem.canRead (l.monomial.area.base+16#64) 8 = true
  secondRead : a.mem.canRead (l.second.area.base+16#64) 8 = true
  regs : EntryRegs l base a
  aligned : a.spAligned = true
  frame : (a.sp - 96#64) &&& 15#64 = 0#64
  save : ∀ i : Fin 12, a.mem.canWrite (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  read : ∀ i : Fin 12, a.mem.canRead (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  image : ∀ s, Effect l.out (stack a) (memory a) (memory s) → (imageAt base .wrapper).CodeLoaded s.mem

theorem Entry.capture (p : Entry l base a) : CaptureFacts a (start a) :=
  capture_effect a p.aligned p.frame p.save

theorem Entry.effect (p : Entry l base a) : Frame (stack a) (memory a) (memory (start a)) :=
  saved_frame p.inputs.room p.capture

open Wrapper (moved)

def prepared (a : State) := moved (start a)
def testedA (a : State) := firstTest (prepared a)
def testedB (a : State) := middleTest (testedA a)
def testedC (a : State) := lastTest (testedB a)

variable (p : Entry l base a)
include p
attribute [local irreducible] start

theorem Entry.prepared_pc : (prepared a).pc = base + 44#64 := by
  change (start a).pc + 16#64 = _
  rw [p.capture.pc,p.regs.pc,BitVec.add_assoc]
  rfl

theorem Entry.contents : Contents l (memory (prepared a)) :=
  (p.effect.effect l.out).inputs p.inputs p.data

theorem Entry.lagrange : (prepared a).readReg64 .x19 = l.lagrange.area.base := by
  have h := p.capture.key.trans p.regs.lagrange
  exact h

theorem Entry.monomial : (prepared a).readReg64 .x20 = l.monomial.area.base := by
  have h := p.capture.msg.trans p.regs.monomial
  exact h

theorem Entry.second : (prepared a).readReg64 .x21 = l.second.area.base := by
  have h := p.capture.signature.trans p.regs.second
  exact h

theorem Entry.output : (prepared a).readReg64 .x22 = l.out := by
  have h := p.capture.work.trans p.regs.output
  exact h

theorem Entry.first_iff : firstCount (prepared a) = 196608#64 ↔ v.lagrange.size = 196608 := by
  change (prepared a).mem.read64 ((prepared a).readReg64 .x19+16#64) = 196608#64 ↔ _
  rw [p.lagrange,← BitVec.toNat_inj]
  change ((memory (prepared a)).read64 _).toNat = 196608 ↔ _
  rw [Source.count p.contents.lagrange]

theorem Entry.first_pc (atTest : (prepared a).pc = base + 44#64) :
    (testedA a).pc = base + (if v.lagrange.size = 196608 then 60#64 else 280#64) := by
  simp only [testedA,firstTest,p.first_iff,atTest,BitVec.add_assoc]
  split <;> rfl

theorem Entry.middle_iff : middleCount (testedA a) = (testedA a).readReg64 .x10 ↔ v.monomial.size = 196608 := by
  change (prepared a).mem.read64 ((prepared a).readReg64 .x20+16#64) = 196608#64 ↔ _
  rw [p.monomial,← BitVec.toNat_inj]
  change ((memory (prepared a)).read64 _).toNat = 196608 ↔ _
  rw [Source.count p.contents.monomial]

theorem Entry.middle_pc (atTest : (testedA a).pc = base + 60#64) :
    (testedB a).pc = base + (if v.monomial.size = 196608 then 72#64 else 280#64) := by
  simp only [testedB,middleTest,p.middle_iff,atTest,BitVec.add_assoc]
  split <;> rfl

theorem Entry.last_iff : lastCount (testedB a) = 6240#64 ↔ v.second.size = 6240 := by
  change (prepared a).mem.read64 ((prepared a).readReg64 .x21+16#64) = 6240#64 ↔ _
  rw [p.second,← BitVec.toNat_inj]
  change ((memory (prepared a)).read64 _).toNat = 6240 ↔ _
  rw [Source.count p.contents.second]

theorem Entry.last_pc (atTest : (testedB a).pc = base + 72#64) :
    (testedC a).pc = base + (if v.second.size = 6240 then 88#64 else 280#64) := by
  simp only [testedC,lastTest,p.last_iff,atTest,BitVec.add_assoc]
  split <;> rfl

#print axioms Entry.capture
#print axioms Entry.effect
#print axioms Entry.prepared_pc
#print axioms Entry.contents
#print axioms Entry.lagrange
#print axioms Entry.monomial
#print axioms Entry.second
#print axioms Entry.output
#print axioms Entry.first_iff
#print axioms Entry.first_pc
#print axioms Entry.middle_iff
#print axioms Entry.middle_pc
#print axioms Entry.last_iff
#print axioms Entry.last_pc

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
