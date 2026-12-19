import Proofs.KzgTrustedSetupOfBytes.Resources
import Proofs.KzgTrustedSetupOfBytes.RISCVDispatch
import Proofs.KzgTrustedSetupOfBytes.RISCVAfter

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout v} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : CPU}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)


def target (c : Series) (base : Addr) := base + BitVec.ofInt 64 (Wrapper.delta c)
def landed (base : Addr) (c : Series) (s : CPU) := Wrapper.entered c base s

theorem AtCall.run (p : Entry l base a) (h : AtCall l base a s c i) :
    Replay base s [[.fetch s.pc 4]] (landed base c s) :=
  Wrapper.call_replay c s h.pc ⟨p.image _ h.progress.effect,p.code _ h.progress.effect⟩

structure Landed (l : Layout v) (base : Addr) (a s t : CPU) (c : Series) (i : Fin c.count) : Prop where
  pc : t.pc = target c base
  input : t.reg 10 = (c.input l i).base
  output : t.reg 11 = (c.output l i).base
  sp : t.reg 2#5 = (stack a).child
  link : t.reg 1 = base + BitVec.ofNat 64 (returnPC c)
  cursor : Cursor l t c i.val
  lagrange : t.reg 9 = s.reg 9
  monomial : t.reg 18 = s.reg 18
  second : t.reg 19 = s.reg 19
  destination : t.reg 20 = s.reg 20
  fixed : BlsXmd.RISCV64.Plain a t
  access : Retained (memory s) (memory t)
  outside : ∀ x, ¬(stack a).returnSlot.Contains x → (memory t).cells x = (memory s).cells x

theorem AtCall.land (_p : Entry l base a) (h : AtCall l base a s c i) :
    Landed l base a s (landed base c s) c i := by
  have r := h.progress.regs

  have k := h.cursor
  refine ⟨rfl,?_,?_,?_,?_,⟨?_,?_,?_⟩,?_,?_,?_,?_,⟨?_,?_⟩,.refl _,fun _ _ => rfl⟩
  all_goals simp (config := {decide := true}) [landed,Wrapper.entered,CPU.reg,CPU.put]
  · simpa (config := {decide := true}) [CPU.reg] using h.input
  · simpa (config := {decide := true}) [CPU.reg] using h.output
  · simpa (config := {decide := true}) [CPU.reg,Stack.child,stack] using r.sp
  · simpa (config := {decide := true}) [CPU.reg] using k.count
  · simpa (config := {decide := true}) [CPU.reg] using k.data
  · simpa (config := {decide := true}) [CPU.reg] using k.output
  · simpa (config := {decide := true}) [CPU.reg] using r.fixed.gp
  · simpa (config := {decide := true}) [CPU.reg] using r.fixed.tp

theorem Landed.effect (p : Entry l base a) (h : AtCall l base a s c i) (j : Landed l base a s t c i) :
    Effect l.out (stack a) (memory a) (memory t) :=
  h.progress.effect.trans ⟨j.access,fun x away _ => j.outside x
    (fun hit => away (Stack.link_in p.inputs.room x hit))⟩

theorem Landed.contents (p : Entry l base a) (h : AtCall l base a s c i) (j : Landed l base a s t c i) :
    Contents l (memory t) := (j.effect p h).inputs p.inputs p.data

#print axioms AtCall.run
#print axioms AtCall.land
#print axioms Landed.effect
#print axioms Landed.contents

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
