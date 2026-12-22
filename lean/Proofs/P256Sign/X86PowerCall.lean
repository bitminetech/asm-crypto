import Proofs.P256Sign.X86PowerReady

namespace Crypto.P256.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Authority)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000

structure PowerCall (os : SignImage.X86_64.System) (base sp pool : BitVec 64) (a : Authority) (s : Cpu) (v : Cell → Nat) : Prop where
  access : PowerAccess os base sp pool a s
  pos : AtScalar os base sp pool 6 s
  state : ScalarState (byteView s.mem) sp 6 v

namespace PowerCall

variable {os base sp pool a s v}

noncomputable def invocation (h : PowerCall os base sp pool a s v) :=
  (h.access.ready h.pos h.state).invocation

theorem input (h : PowerCall os base sp pool a s v) :
    Crypto.Secp256k1.ModPow.X86_64.initialModulus h.invocation.cpu = order ∧
    Crypto.Secp256k1.ModPow.X86_64.initialBase h.invocation.cpu = v .t2 ∧
    Crypto.Secp256k1.ModPow.X86_64.initialExp h.invocation.cpu = order - 2 := by
  have cpu : h.invocation.cpu = s := rfl
  have pos := h.pos
  rw [cpu]
  simp only [Crypto.Secp256k1.ModPow.X86_64.initialModulus,Crypto.Secp256k1.ModPow.X86_64.initialBase,Crypto.Secp256k1.ModPow.X86_64.initialExp,
    Crypto.Secp256k1.ModPow.X86_64.input,Crypto.Secp256k1.ModPow.X86_64.exponentInput,Crypto.Secp256k1.ModPow.X86_64.constants,
    x86_limbs,pos.lhs,pos.rhs,pos.modulus]
  exact ⟨h.access.data.literal.modulus,h.state.read .t2,h.access.data.power⟩

theorem run (h : PowerCall os base sp pool a s v) :
    ∃ t, Crypto.X86_64.Linked.LinkedReplay (PointAffine.X86_64.family (base + destination os .affine)) a s h.invocation.trace t ∧
      PointAffine.X86_64.SignOrder.Powered s t (v .t2) := by
  obtain ⟨m,l,e⟩ := h.input
  exact ⟨h.invocation.returned,PointAffine.X86_64.SignOrder.execute_power h.invocation a (v .t2) rfl m l e⟩

theorem paired {other t v₂} (h : PowerCall os base sp pool a s v) (g : PowerCall os base sp pool other t v₂) :
    h.invocation.trace = g.invocation.trace := by
  have p := h.pos
  have q := g.pos
  have same := h.input.2.2.trans g.input.2.2.symm
  apply Crypto.Secp256k1.ModPow.X86_64.Invocation.public_trace
  exact ⟨⟨p.stack.trans q.stack.symm,p.lhs.trans q.lhs.symm,p.rhs.trans q.rhs.symm,
    p.modulus.trans q.modulus.symm,p.output.trans q.output.symm⟩,same,p.link.trans q.link.symm⟩

end PowerCall
end Crypto.P256.Sign.X86_64
