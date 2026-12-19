import Proofs.BlsVerify.X86Via
import Proofs.BlsCoreVerify.X86Entry
import Proofs.BlsVerify.Landing
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsVerify.X86_64.Stages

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
open Crypto.BlsVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


def coreBase (fast : Bool) (base : Val) := CallSite.core.target fast base

theorem Entry.step (p : Entry l msg dst base fast auth a) (fit : l.fits) :
    Entered fast base .core (checked a) (launch fast a) :=
  entered_effect .core (p.next_pc fit) p.checked_regs.live (p.targets .core)


attribute [local irreducible] launch

theorem Entry.landing (p : Entry l msg dst base fast auth a) (fit : l.fits) :
    Landing (stack a) (BlsCoreVerify.X86_64.Stages.stack (launch fast a)) (memory (start a)) (memory (launch fast a)) := by
  have e := p.step fit
  have sp : (launch fast a).regs.get .rsp = (stack a).child := by
    rw [e.stack,p.checked_stack]
    rfl
  refine ⟨⟨sp,by change 3768 ≤ 3768;exact le_rfl⟩,?_,?_⟩

  · exact BlsHashToG2Point.X86_64.Stages.byte_retained _ _
  · intro q away
    unfold memory
    rw [e.memory,Crypto.X86_64.byteView_write64,p.checked_stack]
    unfold checked
    exact BlsPairingCheck.outside_store _ _ (a := (stack a).child) (Stack_link_valid p.inputs.room) q away

theorem Entry.child_regs (p : Entry l msg dst base fast auth a) (fit : l.fits) :
    BlsCoreVerify.X86_64.Stages.EntryRegs l.child msg (coreBase fast base) (launch fast a) := by
  have h := p.step fit
  have r := p.checked_regs
  exact ⟨h.pc,h.first.trans r.key,h.second.trans r.message,h.third.trans r.signature,
    h.fourth.trans (congrArg (· + 8#64) r.work),h.slot.trans r.output,h.live⟩

theorem Entry.sent (p : Entry l msg dst base fast auth a) (fit : l.fits) :
    Frame (stack a) (memory a) (memory (launch fast a)) :=
  (p.landing fit).frame p.effect p.inputs.room

theorem Entry.worker (p : Entry l msg dst base fast auth a) (fit : l.fits) :
    BlsCoreVerify.Arguments l.child (BlsCoreVerify.X86_64.Stages.stack (launch fast a)) msg dst ∧
    BlsCoreVerify.Contents l.child msg dst (memory (launch fast a)) :=
  ⟨p.inputs.worker fit (p.landing fit).nested,
   ((p.sent fit).saved p.inputs p.data).toContents⟩

#print axioms Entry.step
#print axioms Entry.landing
#print axioms Entry.child_regs
#print axioms Entry.sent
#print axioms Entry.worker

end Crypto.BlsVerify.X86_64.Stages
