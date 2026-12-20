import Proofs.P256Verify.ARMPowerReady

namespace Crypto.P256.Verify.ARM64
open Sign (order)
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
open Crypto.BlsFp12Mul.ARM64 (view_reg view_sp view_pc)

structure PowerCall (base sp pool : BitVec 64) (s : State) (v : Cell → Nat) : Prop where
  access : PowerAccess base sp pool s
  pos : AtScalar base sp pool 1 s
  state : ScalarState s.mem sp 1 v

namespace PowerCall

variable {base sp pool s v}

noncomputable def invocation (h : PowerCall base sp pool s v) :=
  (h.access.ready h.pos h.state).invocation

theorem input (h : PowerCall base sp pool s v) :
    Crypto.Secp256k1.ModPow.ARM64.modulusValue h.invocation.cpu = order ∧
    Crypto.Secp256k1.ModPow.ARM64.originalBase h.invocation.cpu = v .t ∧
    Crypto.Secp256k1.ModPow.ARM64.exponentInput h.invocation.cpu = order - 2 := by
  have cpu : h.invocation.cpu = PointAffine.ARM64.powerView (base + destination .affine) s := rfl
  have pos := h.pos
  rw [cpu]
  simp only [Crypto.Secp256k1.ModPow.ARM64.modulusValue,Crypto.Secp256k1.ModPow.ARM64.originalBase,Crypto.Secp256k1.ModPow.ARM64.exponentInput,
    Crypto.Secp256k1.ModPow.ARM64.baseInput,
    PointAffine.ARM64.powerView,PointAffine.ARM64.view_limbs,view_reg,pos.lhs,pos.rhs,pos.modulus]
  exact ⟨h.access.data.literal.modulus,h.state.read .t,h.access.data.power⟩

theorem run (h : PowerCall base sp pool s v) :
    ∃ t, Crypto.ARM64.Linked.LinkedExecution (PointAffine.ARM64.imageAt (base + destination .affine)) s h.invocation.trace t ∧
      PointAffine.ARM64.SignOrder.Powered (base + destination .affine) s t (v .t) := by
  obtain ⟨m,l,e⟩ := h.input
  exact PointAffine.ARM64.SignOrder.execute_power s h.invocation (v .t) rfl m l e

theorem paired {t v₂} (h : PowerCall base sp pool s v) (g : PowerCall base sp pool t v₂) :
    h.invocation.trace = g.invocation.trace := by
  have p := h.pos
  have q := g.pos
  have same := h.input.2.2.trans g.input.2.2.symm
  apply Crypto.Secp256k1.ModPow.ARM64.Invocation.public_trace
  have ca : h.invocation.cpu = PointAffine.ARM64.powerView (base + destination .affine) s := rfl
  have cb : g.invocation.cpu = PointAffine.ARM64.powerView (base + destination .affine) t := rfl
  refine ⟨⟨?_,?_,?_⟩,?_,same⟩
  · simpa only [ca,cb,PointAffine.ARM64.powerView,view_pc] using p.pc.trans q.pc.symm
  · simpa only [ca,cb,PointAffine.ARM64.powerView,view_sp] using p.stack.trans q.stack.symm
  · intro reg member
    simp only [Crypto.Secp256k1.ModPow.ARM64.entryRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · simpa only [ca,cb,PointAffine.ARM64.powerView,view_reg] using p.lhs.trans q.lhs.symm
    · simpa only [ca,cb,PointAffine.ARM64.powerView,view_reg] using p.rhs.trans q.rhs.symm
    · simpa only [ca,cb,PointAffine.ARM64.powerView,view_reg] using p.modulus.trans q.modulus.symm
    · simpa only [ca,cb,PointAffine.ARM64.powerView,view_reg] using p.output.trans q.output.symm
  · simpa only [ca,cb,PointAffine.ARM64.powerView,view_reg] using p.link.trans q.link.symm

end PowerCall
end Crypto.P256.Verify.ARM64
