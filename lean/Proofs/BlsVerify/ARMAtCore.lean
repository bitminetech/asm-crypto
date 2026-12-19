import Proofs.BlsVerify.ARMVia
import Proofs.BlsCoreVerify.ARMEntry
import Proofs.BlsVerify.Landing
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : State}

attribute [local irreducible] start checked


def coreBase (base : Address) := base + BitVec.ofInt 64 arm64CoreDelta

theorem Entry.step (p : Entry l msg dst base a) (fit : l.fits) :
    Entered .core base (checked a) (launch a) :=
  entered_effect .core base _ (p.next_pc fit)


attribute [local irreducible] launch

theorem Entry.landing (p : Entry l msg dst base a) (fit : l.fits) :
    Landing (stack a) (BlsCoreVerify.ARM64.Stages.stack (launch a)) (memory (start a)) (memory (launch a)) := by
  have e := p.step fit
  have sp : (launch a).sp = (stack a).child := by
    rw [e.stack,p.checked_stack]
    exact (BitVec.sub_zero _).symm
  refine ⟨⟨sp,by change 3968 ≤ 3968;exact le_rfl⟩,?_,?_⟩

  · unfold memory
    rw [e.memory]
    unfold checked
    exact .refl _
  · intro p _
    unfold memory
    rw [e.memory]
    unfold checked
    rfl

theorem Entry.child_regs (p : Entry l msg dst base a) (fit : l.fits) :
    BlsCoreVerify.ARM64.Stages.EntryRegs l.child msg (coreBase base) (launch a) := by
  have h := p.step fit
  have r := p.checked_regs
  exact ⟨h.pc,h.first.trans r.key,h.second.trans r.message,h.third.trans r.signature,
    h.fourth.trans (congrArg (· + 8#64) r.work),h.output.trans r.output,h.live.trans r.live⟩

theorem Entry.sent (p : Entry l msg dst base a) (fit : l.fits) :
    Frame (stack a) (memory a) (memory (launch a)) :=
  (p.landing fit).frame p.effect p.inputs.room

theorem Entry.worker (p : Entry l msg dst base a) (fit : l.fits) :
    BlsCoreVerify.Arguments l.child (BlsCoreVerify.ARM64.Stages.stack (launch a)) msg dst ∧
    BlsCoreVerify.Contents l.child msg dst (memory (launch a)) :=
  ⟨p.inputs.worker fit (p.landing fit).nested,
   ((p.sent fit).saved p.inputs p.data).toContents⟩

#print axioms Entry.step
#print axioms Entry.landing
#print axioms Entry.child_regs
#print axioms Entry.sent
#print axioms Entry.worker

end Crypto.BlsVerify.ARM64.Stages
