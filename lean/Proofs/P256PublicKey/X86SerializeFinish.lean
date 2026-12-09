import Proofs.P256PublicKey.X86SerializeFrame

namespace Crypto.P256.PublicKey.X86_64

open X86
open Crypto.Poly1305.X86_64 (immediate_effect)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

/-- Serializer status and ABI state before the caller's restore sequence. -/
theorem serialized_state (s : Cpu) (live : s.ms = none) :
    (serialized s).regs.get .rax = 0#64 ∧
    (serialized s).regs.get .rsp = s.regs.get .rsp ∧
    (serialized s).regs.get .rbp = s.regs.get .rbp ∧
    (serialized s).mem = (emittedY s).mem ∧
    (serialized s).rip = s.rip + 153#64 ∧ (serialized s).ms = none := by
  have tag := tag_effect s live
  have tagLive : (tagged s).ms = none := by rw [tagged, tag]; exact live
  have tagPC : (tagged s).rip = s.rip + 4#64 := by rw [tagged, tag]
  have xLoad := coordinate_loaded (tagged s) 224 tagLive
  have xLive : (loadedX s).ms = none := xLoad.live.trans tagLive
  have xStore := coordinate_emitted (loadedX s) 1 xLive
  have xStoreLive : (emittedX s).ms = none := xStore.live.trans xLive
  have yLoad := coordinate_loaded (emittedX s) 256 xStoreLive
  have yLive : (loadedY s).ms = none := yLoad.live.trans xStoreLive
  have yStore := coordinate_emitted (loadedY s) 33 yLive
  have yStoreLive : (emittedY s).ms = none := yStore.live.trans yLive
  have phases := serializer_phases s live
  have pc : (emittedY s).rip = s.rip + 148#64 := by
    have a : (emittedY s).rip = (loadedY s).rip + 40#64 := yStore.pc
    have b : (loadedY s).rip = (emittedX s).rip + 32#64 := yLoad.pc
    have c : (emittedX s).rip = (loadedX s).rip + 40#64 := xStore.pc
    have d : (loadedX s).rip = (tagged s).rip + 32#64 := xLoad.pc
    rw [a, b, c, d, tagPC]
    bv_omega
  unfold serialized
  rw [show (⟨.mov .d (.reg .rax) (.imm 0), 5⟩ : Instr) =
    Crypto.Poly1305.X86_64.immediate .rax 0 from rfl,
    immediate_effect _ _ _ (by decide) yStoreLive]
  simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne,
    phases.2.2.2.2.2.1, phases.2.2.2.2.2.2.1, pc, BitVec.add_assoc, yStoreLive]

end Crypto.P256.PublicKey.X86_64
