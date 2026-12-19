import Proofs.BlsFastAggregateVerify.X86Via
import Proofs.BlsFastVerify.X86Entry
import Proofs.BlsFastAggregateVerify.Landing
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerify.X86_64.Stages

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
open Crypto.BlsFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


def coreBase (fast : Bool) (base : Val) := CallSite.core.target fast base

theorem Entry.step (p : Entry l msg dst base fast auth a) (fit : l.fits) :
    Entered fast base .core (checked a) (launch fast a) :=
  entered_effect .core (p.next_pc fit) p.checked_regs.live (p.targets .core)


attribute [local irreducible] launch

theorem Entry.landing (p : Entry l msg dst base fast auth a) (fit : l.fits) :
    Landing (stack a) (BlsFastVerify.X86_64.Stages.stack (launch fast a)) (memory (start a)) (memory (launch fast a)) := by
  have e := p.step fit
  have sp : (launch fast a).regs.get .rsp = (stack a).child := by
    rw [e.stack,p.checked_stack]
    rfl
  refine ⟨⟨sp,by change 4024 ≤ 4024;exact le_rfl⟩,?_,?_⟩

  · exact BlsHashToG2Point.X86_64.Stages.byte_retained _ _
  · intro q away
    unfold memory
    rw [e.memory,Crypto.X86_64.byteView_write64,p.checked_stack]
    unfold checked
    exact BlsPairingCheck.outside_store _ _ (a := (stack a).child) (Stack_link_valid p.inputs.room) q away

theorem Entry.child_regs (p : Entry l msg dst base fast auth a) (fit : l.fits) :
    BlsFastVerify.X86_64.Stages.EntryRegs l.child msg (coreBase fast base) (launch fast a) := by
  have h := p.step fit
  have r := p.checked_regs
  exact ⟨h.pc,h.first.trans r.key,h.second.trans r.message,h.third.trans r.signature,
    h.fourth.trans (congrArg (· + 8#64) r.work),h.slot.trans r.output,h.live⟩

theorem Entry.sent (p : Entry l msg dst base fast auth a) (fit : l.fits) :
    Frame (stack a) (memory a) (memory (launch fast a)) :=
  (p.landing fit).frame p.effect p.inputs.room

theorem Entry.worker (p : Entry l msg dst base fast auth a) (fit : l.fits) :
    BlsFastVerify.Space l.child (BlsFastVerify.X86_64.Stages.stack (launch fast a)) msg dst ∧
    BlsFastVerify.Contents l.child msg dst (memory (launch fast a)) :=
  ⟨p.inputs.worker fit (p.landing fit).nested (by change 192 ≤ 248;decide) (by
      rw [Stack.body,(p.landing fit).nested.sp,Stack.child,Stack.body]
      change (((stack a).sp - 56#64 - 8#64 - 248#64).toNat % 8 = 0)
      have h := p.stackAligned
      simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega),
   ((p.sent fit).saved p.inputs p.data).toContents⟩

#print axioms Entry.step
#print axioms Entry.landing
#print axioms Entry.child_regs
#print axioms Entry.sent
#print axioms Entry.worker

end Crypto.BlsFastAggregateVerify.X86_64.Stages
