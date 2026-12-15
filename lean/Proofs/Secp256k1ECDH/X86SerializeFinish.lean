import Proofs.Secp256k1ECDH.X86SerializeFrame

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86
open Crypto.Poly1305.X86_64 (immediate_effect)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

/-- Serializer status and ABI state before the caller's restore sequence. -/
theorem serialized_state (s : Cpu) (live : s.ms = none) :
    (serialized s).regs.get .rax = 0#64 ∧
    (serialized s).regs.get .rsp = s.regs.get .rsp ∧
    (serialized s).regs.get .rbp = s.regs.get .rbp ∧
    (serialized s).mem = (emittedX s).mem ∧
    (serialized s).rip = s.rip + 94#64 ∧ (serialized s).ms = none := by
  have tag := tag_effect s live
  have tagLive : (tagged s).ms = none := tag.live
  have tagPC : (tagged s).rip = s.rip + 17#64 := tag.pc
  have xLoad := coordinate_loaded (tagged s) 224 tagLive
  have xLive : (loadedX s).ms = none := xLoad.live.trans tagLive
  have xStore := coordinate_emitted (loadedX s) 1 xLive
  have xStoreLive : (emittedX s).ms = none := xStore.live.trans xLive
  have phases := serializer_phases s live
  have pc : (emittedX s).rip = s.rip + 89#64 := by
    have c : (emittedX s).rip = (loadedX s).rip + 40#64 := xStore.pc
    have d : (loadedX s).rip = (tagged s).rip + 32#64 := xLoad.pc
    rw [c, d, tagPC]
    bv_omega
  unfold serialized
  rw [show (⟨.mov .d (.reg .rax) (.imm 0), 5⟩ : Instr) =
    Crypto.Poly1305.X86_64.immediate .rax 0 from rfl,
    immediate_effect _ _ _ (by decide) xStoreLive]
  simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne,
    phases.2.2.2.1, phases.2.2.2.2.1, pc, BitVec.add_assoc, xStoreLive]

end Crypto.Secp256k1.ECDH.X86_64
