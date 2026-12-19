import Proofs.BlsEthFastAggregateVerify.RISCVBridge

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : CPU}

attribute [local irreducible] start checked


attribute [local irreducible] launch

theorem Entry.fixed (p : Entry l msg dst base a) : BlsXmd.RISCV64.Plain a (checked a) := by
  have eq (u : CPU) : (afterGate u).reg 3 = u.reg 3 ∧ (afterGate u).reg 4 = u.reg 4 := by
    simp (config := {decide := true}) [afterGate,CPU.reg,CPU.put]
  unfold checked
  exact ⟨(eq _).1.trans p.capture.gp,(eq _).2.trans p.capture.tp⟩

theorem Entry.screen_fixed (p : Entry l msg dst base a) : BlsXmd.RISCV64.Plain a (screen a) := by
  apply p.fixed.trans
  constructor <;> simp (config := {decide := true}) [screen,inspected,CPU.reg,CPU.put]

structure Ready (l : Layout) (base : Address) (short : Route) (a s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (reportOffset short)
  sp : s.reg 2#5 = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  answer : Answer l (stack a) (memory a) (memory s) (BitVec.ofNat 64 short.toNat)
  fixed : BlsXmd.RISCV64.Plain a s

theorem Entry.reject (p : Entry l msg dst base a) (bad : ¬l.fits) :
    Ready l base .insufficient a (checked a) := by
  refine ⟨p.small_pc bad,p.checked_stack,?_,p.frame_checked.short p.inputs bad,p.fixed⟩
  unfold checked
  exact fun _ _ => rfl

theorem Entry.accept (p : Entry l msg dst base a) (fit : l.verifies)
    (h : BlsFastVerify.RISCV64.Stages.Outcome l.child (launch base a) s) :
    Ready l base .worker a s := by
  have e := p.step fit
  have u := p.landing fit
  refine ⟨?_,?_,u.saved p.inputs h.effect,(p.sent fit).success p.inputs fit u.nested h.effect h.result,?_⟩
  · exact h.pc.trans e.link
  · exact h.abi.stack.trans (e.stack.trans p.screen_stack)
  · exact ⟨h.abi.gp.trans (e.gp.trans p.screen_fixed.gp),h.abi.tp.trans (e.tp.trans p.screen_fixed.tp)⟩

variable {short : Route}

theorem Ready.exit (p : Entry l msg dst base a) (h : Ready l base short a s) :
    Exit a (report short s) := by

  refine ⟨spill_valid p.inputs.room,?_,spill_kept p.inputs.room p.capture h.saved,?_,?_⟩
  · simpa (config := {decide := true}) [report,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance] using h.sp
  · simpa (config := {decide := true}) [report,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance] using h.fixed.gp
  · simpa (config := {decide := true}) [report,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance] using h.fixed.tp

#print axioms Entry.fixed
#print axioms Entry.screen_fixed
#print axioms Entry.reject
#print axioms Entry.accept
#print axioms Ready.exit

end Crypto.BlsEthFastAggregateVerify.RISCV64.Stages
