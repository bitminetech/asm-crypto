import Proofs.KzgTrustedSetupOfBytes.Resources
import Proofs.KzgTrustedSetupOfBytes.ARMDispatch
import Proofs.KzgTrustedSetupOfBytes.ARMAfter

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

variable {fast : Bool}
variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)


def target (c : Series) (base : Address) := base + BitVec.ofInt 64 (Wrapper.delta c)
def landed (base : Address) (c : Series) (s : State) := Wrapper.entered c base s

theorem AtCall.run (p : Entry l base a) (h : AtCall l base fast a s c i) :
    LinkedExecution (imageAt base) s (Wrapper.callLog c base s.sp) (landed base c s) :=
  Wrapper.call_replay c s h.pc (p.image _ h.progress.effect) h.progress.regs.live

structure Landed (l : Layout v) (base : Address) (fast : Bool) (a s t : State) (c : Series) (i : Fin c.count) : Prop where
  pc : t.pc = target c base
  input : t.readReg64 .x0 = (c.input l i).base
  output : t.readReg64 .x1 = (c.output l i).base
  sp : t.sp = (stack a).child
  link : t.readReg64 .lr = base + BitVec.ofNat 64 (returnPC c)
  cursor : Cursor l t c i.val
  lagrange : t.readReg64 .x19 = s.readReg64 .x19
  monomial : t.readReg64 .x20 = s.readReg64 .x20
  second : t.readReg64 .x21 = s.readReg64 .x21
  destination : t.readReg64 .x22 = s.readReg64 .x22
  live : t.status = .Running
  fixed : BlsCoreVerify.ARM64.Stages.Fixed fast a t
  access : Retained (memory s) (memory t)
  outside : ∀ x, ¬(stack a).returnSlot.Contains x → (memory t).cells x = (memory s).cells x

theorem AtCall.land (_p : Entry l base a) (h : AtCall l base fast a s c i) :
    Landed l base fast a s (landed base c s) c i := by
  have r := h.progress.regs

  exact ⟨rfl,h.input,h.output,by change s.sp = _;rw [r.sp];change (stack a).body = (stack a).body - 0#64;rw [BitVec.sub_zero],
    rfl,⟨h.cursor.count,h.cursor.data,h.cursor.output⟩,rfl,rfl,rfl,rfl,r.live,⟨r.fixed.platform,r.fixed.vectors,r.fixed.scalar,r.fixed.fpsr,r.fixed.threadPointer⟩,.refl _,fun _ _ => rfl⟩

theorem Landed.effect (p : Entry l base a) (h : AtCall l base fast a s c i) (j : Landed l base fast a s t c i) :
    Effect l.out (stack a) (memory a) (memory t) :=
  h.progress.effect.trans ⟨j.access,fun x away _ => j.outside x
    (fun hit => away (Stack.link_in p.inputs.room x hit))⟩

theorem Landed.contents (p : Entry l base a) (h : AtCall l base fast a s c i) (j : Landed l base fast a s t c i) :
    Contents l (memory t) := (j.effect p h).inputs p.inputs p.data

#print axioms AtCall.run
#print axioms AtCall.land
#print axioms Landed.effect
#print axioms Landed.contents

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
