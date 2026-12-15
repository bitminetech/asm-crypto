import Proofs.P256ECDH.X86SerializeFrame

namespace Crypto.P256.ECDH.X86_64

open Crypto.P256.PublicKey (orderWords valid)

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
    (serialized s).rip = s.rip + 77#64 ∧ (serialized s).ms = none := by
  have load : CoordinateLoaded 224 s (loadedX s) := coordinate_loaded s 224 live
  have store : CoordinateEmitted 0 (loadedX s) (emittedX s) := coordinate_emitted _ _ (load.live.trans live)
  have yStoreLive := store.live.trans (load.live.trans live)
  have pc : (emittedX s).rip = s.rip + 72#64 := by rw [store.pc,load.pc,BitVec.add_assoc]; rfl
  have stack := store.stack.trans load.stack
  have ptr := store.output.trans load.output
  unfold serialized
  rw [show (⟨.mov .d (.reg .rax) (.imm 0), 5⟩ : Instr) =
    Crypto.Poly1305.X86_64.immediate .rax 0 from rfl,
    immediate_effect _ _ _ (by decide) yStoreLive]
  simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne,
    stack,ptr, pc, BitVec.add_assoc, yStoreLive]

end Crypto.P256.ECDH.X86_64
