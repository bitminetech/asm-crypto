import Proofs.BlsMiller.ARMResources
import Proofs.BlsMillerDouble.ARMPrepare
import Proofs.BlsMillerAdd.ARMPrepare
import Proofs.BlsFp6Mul.ARMAddSub

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1250000
namespace Crypto.BlsMiller.ARM64

open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)
open Crypto.BlsMillerDouble.ARM64 (unary second)
open Arm64 (State)

theorem aligned_offset (base offset : Word) (baseAligned : base.toNat % 8 = 0)
    (offsetAligned : offset.toNat % 8 = 0) : (base + offset).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, baseAligned, offsetAligned]

theorem keep_platform {s t : Arm64.State} (frame : RegisterFrame nativeSaved s t) :
    RegisterFrame keepPlatform s t := by
  refine ⟨?_, frame.vectors, frame.fpsr, frame.threadPointer⟩
  intro register saved
  apply frame.regs register
  have bound : 18 ≤ register.toNat ∧ register.toNat ≤ 29 := by
    simpa [keepPlatform] using saved
  simpa [nativeSaved] using And.intro bound.1 (show register.toNat ≤ 30 by omega)

structure Call (k : Bool) (base : Word) (l : Layout) (own : Nat) (s : State) (t : Stage) : Prop where
  ctx : Context k base l own s
  ports : Ports l t
  operands : Operands l t s.mem
  leftRead : t.left.bank ≠ .line
  rightRead : t.right.bank ≠ .line
  canAdd : t.op = .add → k = false
  pc : s.pc = anchor k base t.op
  live : s.status = .Running
  stack : s.sp = l.work
  link : (s.readReg64 .lr).toNat % 4 = 0
  first : s.readReg64 .x0 = (l.slot t.left).base
  secondArg : s.readReg64 .x1 = second l t
  output : s.readReg64 (if unary t.op then .x1 else .x2) = (l.slot t.out).base

abbrev Trace := List InstructionObservation

structure Returns (k : Bool) (base : Word) (l : Layout) (s : State) (t : Stage)
    (events : Trace) (out : State) : Prop where
  path : Path k base s events out
  effect : StageEffect l t s.mem out.mem
  pc : out.pc = s.readReg64 .lr
  live : out.status = .Running
  stack : out.sp = s.sp
  frame : RegisterFrame keepPlatform s out

variable {k : Bool} {base : Word} {s out : State} {l : Layout} {own : Nat} {t : Stage} {es : Trace}

theorem Call.sp (c : Call k base l own s t) : s.spAligned = true := by
  rw [Arm64.State.spAligned,c.stack]
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change l.work.toNat &&& (2^4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact c.ctx.bounds.aligned.work

theorem Call.frame (c : Call k base l own s t) (n : Nat) :
    (⟨s.sp - BitVec.ofNat 64 n,n⟩ : Region) = below l n 0 := by
  simp [below,c.stack]

theorem Call.target (c : Call k base l own s t) (op : BlsMiller.Op) :
    (anchor k base op).toNat % 4 = 0 := by
  have align := c.ctx.bounds.alignedBase
  unfold anchor
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,
    show base.toNat % 4 = 0 by omega]
  cases k <;> cases op <;> decide +kernel

theorem Call.fixed (c : Call k base l own s t) {r : Region} (keep : Fixed l own r) :
    (l.slot t.out).Disjoint r :=
  c.ctx.bounds.space.output_fixed c.ports.output c.ports.writable keep

theorem Returns.advance (r : Returns k base l s t es out) (a : Context k base l own s) :
    Context k base l own out := by
  have b := a.bounds.space
  apply a.advance r.path
  intro p away
  exact r.effect.frame p (fun h => away (.inr (.inr (b.toGeometry.spill_inside b.toExtents p h))))
    (fun h => away (b.owned_slot r.effect.fits r.effect.writable p h))

#print axioms aligned_offset
#print axioms keep_platform
#print axioms Call.sp
#print axioms Call.frame
#print axioms Call.target
#print axioms Call.fixed
#print axioms Returns.advance

end Crypto.BlsMiller.ARM64
