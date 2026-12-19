import Proofs.BlsEthFastAggregateVerify.ARMVia
import Proofs.BlsFastVerify.ARMEntry
import Proofs.BlsEthFastAggregateVerify.Landing
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.ARM64.Stages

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
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : State}

attribute [local irreducible] start checked screen


def coreBase (base : Address) := base + BitVec.ofInt 64 arm64CoreDelta

theorem Entry.step (p : Entry l msg dst base a) (fit : l.verifies) :
    Entered .core base (screen a) (launch a) :=
  entered_effect .core base _ (p.worker_pc fit)


attribute [local irreducible] launch

theorem Entry.landing (p : Entry l msg dst base a) (fit : l.verifies) :
    Landing (stack a) (BlsFastVerify.ARM64.Stages.stack (launch a)) (memory (start a)) (memory (launch a)) := by
  have e := p.step fit
  have sp : (launch a).sp = (stack a).child := by
    rw [e.stack,p.screen_stack]
    exact (BitVec.sub_zero _).symm
  refine ⟨⟨sp,by change 4256 ≤ 4256;exact le_rfl⟩,?_,?_⟩

  · unfold memory
    rw [e.memory]
    unfold screen inspected checked
    exact .refl _
  · intro p _
    unfold memory
    rw [e.memory]
    unfold screen inspected checked
    rfl

theorem Entry.child_regs (p : Entry l msg dst base a) (fit : l.verifies) :
    BlsFastVerify.ARM64.Stages.EntryRegs l.child msg (coreBase base) (launch a) := by
  have h := p.step fit
  have r := p.screen_regs
  exact ⟨h.pc,h.first.trans r.key,h.second.trans r.message,h.third.trans r.signature,
    h.fourth.trans (congrArg (· + 8#64) r.work),h.output.trans r.output,h.live.trans r.live⟩

theorem Entry.sent (p : Entry l msg dst base a) (fit : l.verifies) :
    Frame (stack a) (memory a) (memory (launch a)) :=
  (p.landing fit).frame p.effect p.inputs.room

theorem Entry.worker (p : Entry l msg dst base a) (fit : l.verifies) :
    BlsFastVerify.Space l.child (BlsFastVerify.ARM64.Stages.stack (launch a)) msg dst ∧
    BlsFastVerify.Contents l.child msg dst (memory (launch a)) :=
  ⟨p.inputs.worker fit.1 (p.landing fit).nested (by change 192 ≤ 288;decide) (by
      rw [Stack.body,(p.landing fit).nested.sp,Stack.child,Stack.body]
      change (((stack a).sp - 96#64 - 0#64 - 288#64).toNat % 8 = 0)
      have h := p.stackAligned
      simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega),
   ((p.sent fit).saved p.inputs p.data).toContents⟩

#print axioms Entry.step
#print axioms Entry.landing
#print axioms Entry.child_regs
#print axioms Entry.sent
#print axioms Entry.worker

end Crypto.BlsEthFastAggregateVerify.ARM64.Stages
