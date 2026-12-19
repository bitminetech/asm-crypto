import Proofs.BlsPairingCheck.X86Linked

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

/-- Two additional register-only forms in the pairing wrapper. -/
inductive RegisterForm : Instr → Prop where
  | scale : RegisterForm ⟨.imulr .q .rbx (.reg .r15) (some 576),7⟩
  | equal : RegisterForm ⟨.setcc .e (.reg .rax),3⟩

def registerFamily (base : Word) : Family Unit where
  bytes _ := bytes hasADX
  address _ := base
  decoder _ := decodeChunk
  form _ := RegisterForm
  observes _ _ _ := some []
  observes_overlay _ _ _ _ := rfl
  memory_effect := by
    intro region i form s m data live seen agree
    have overlay : ({s with mem := m} : Cpu).ms = none := live
    cases form with
    | scale =>
      rw [step_imulr .q .rbx (.reg .r15) (some 576) live (by decide) rfl,
        step_imulr .q .rbx (.reg .r15) (some 576) overlay (by decide) rfl]
      exact ⟨.none,fun _ h => h.elim,rfl,rfl⟩
    | equal =>
      rw [step_setcc_reg .e .rax live,step_setcc_reg .e .rax overlay]
      exact ⟨.none,fun _ h => h.elim,rfl,rfl⟩
  platform := by
    intro region i form s live
    cases form with
    | scale => rw [step_imulr .q .rbx (.reg .r15) (some 576) live (by decide) rfl];rfl
    | equal => rw [step_setcc_reg .e .rax live];rfl

theorem register_bytes (base : Word) : (registerFamily base).bytes () = (wrapper base).bytes () := rfl

theorem register_decoder (base : Word) :
    (registerFamily base).decoder () = (wrapper base).decoder () := rfl

#print axioms register_bytes
#print axioms register_decoder

end Crypto.BlsPairingCheck.X86_64
