import Proofs.P256Verify.RISCVPowerReady

namespace Crypto.P256.Verify.RISCV64
open Sign (order)
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
open Crypto.BlsFp6Mul.RISCV64 (view_register view_pc)

structure PowerCall (base sp pool : BitVec 64) (s : CPU) (v : Cell → Nat) : Prop where
  access : PowerAccess base sp pool s
  pos : AtScalar base sp pool 1 s
  state : ScalarState s.mem sp 1 v

namespace PowerCall

variable {base sp pool s v}

noncomputable def invocation (h : PowerCall base sp pool s v) :=
  (h.access.ready h.pos h.state).invocation

theorem input (h : PowerCall base sp pool s v) :
    Crypto.Secp256k1.ModPow.RISCV64.initialModulus h.invocation.cpu = order ∧
    Crypto.Secp256k1.ModPow.RISCV64.initialBase h.invocation.cpu = v .t ∧
    Crypto.Secp256k1.ModPow.RISCV64.initialExponent h.invocation.cpu = order - 2 := by
  have cpu : h.invocation.cpu = PointAffine.RISCV64.powerView (base + destination .affine) s := rfl
  have pos := h.pos
  rw [cpu]
  simp only [Crypto.Secp256k1.ModPow.RISCV64.initialModulus,Crypto.Secp256k1.ModPow.RISCV64.initialBase,Crypto.Secp256k1.ModPow.RISCV64.initialExponent,
    Crypto.Secp256k1.ModPow.RISCV64.input,Crypto.Secp256k1.ModPow.RISCV64.exponentInput,Crypto.Secp256k1.ModPow.RISCV64.configuration,
    PointAffine.RISCV64.powerView,PointAffine.RISCV64.view_limbs,view_register,pos.lhs,pos.rhs,pos.modulus]
  exact ⟨h.access.data.literal.modulus,h.state.read .t,h.access.data.power⟩

theorem run (h : PowerCall base sp pool s v) :
    ∃ t, Crypto.RISCV64.Linked.Replay (PointAffine.RISCV64.imagesAt (base + destination .affine)) s h.invocation.trace t ∧
      PointAffine.RISCV64.SignOrder.Powered (base + destination .affine) s t (v .t) := by
  obtain ⟨m,l,e⟩ := h.input
  exact PointAffine.RISCV64.SignOrder.execute_power s h.invocation (v .t) rfl m l e

theorem paired {t v₂} (h : PowerCall base sp pool s v) (g : PowerCall base sp pool t v₂) :
    h.invocation.trace = g.invocation.trace := by
  have p := h.pos
  have q := g.pos
  have same := h.input.2.2.trans g.input.2.2.symm
  apply Crypto.Secp256k1.ModPow.RISCV64.Invocation.public_trace
  have ca : h.invocation.cpu = PointAffine.RISCV64.powerView (base + destination .affine) s := rfl
  have cb : g.invocation.cpu = PointAffine.RISCV64.powerView (base + destination .affine) t := rfl
  refine ⟨⟨?_,?_⟩,same,?_⟩
  · simpa only [ca,cb,PointAffine.RISCV64.powerView,view_pc] using p.pc.trans q.pc.symm
  · intro reg member
    simp only [Crypto.Secp256k1.ModPow.RISCV64.entryPublic, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Crypto.RISCV64.reg_zero,Crypto.RISCV64.reg_zero]
    · simpa only [ca,cb,PointAffine.RISCV64.powerView,view_register] using p.stack.trans q.stack.symm
    · simpa only [ca,cb,PointAffine.RISCV64.powerView,view_register] using p.lhs.trans q.lhs.symm
    · simpa only [ca,cb,PointAffine.RISCV64.powerView,view_register] using p.rhs.trans q.rhs.symm
    · simpa only [ca,cb,PointAffine.RISCV64.powerView,view_register] using p.modulus.trans q.modulus.symm
    · simpa only [ca,cb,PointAffine.RISCV64.powerView,view_register] using p.output.trans q.output.symm
  · simpa only [ca,cb,PointAffine.RISCV64.powerView,view_register] using p.link.trans q.link.symm

end PowerCall
end Crypto.P256.Verify.RISCV64
