import Proofs.Secp256k1Sign.RISCVSelected
import Proofs.Secp256k1Sign.RISCVGenerator

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd (Words)
open PublicKey (orderWords orderWords_value valid)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] runOps observations generatorX scalarCalls eligible operand nonceValue

def stageState (s : CPU) := runOps stageCode s
def stageTrace (s : CPU) := observations stageCode s

structure DrawStart (base : BitVec 64) (s : CPU) (d e : Fn) (z : Slots) : Prop where
  context : ScalarContext base (s.reg 2) (s.reg 25) s
  pc : s.pc = base + 0x63a#64
  frame : SigningFrame s.mem (s.reg 2) d.val e.val
  slots : SlotsAt s.mem (s.reg 2) z
  winner : s.reg 20 = bit64 z.full
  table : (orderPool base).base.toNat % 8 = 0

variable {base d e z} {s t : CPU}

theorem DrawStart.replay (h : DrawStart base s d e z) :
    Crypto.RISCV64.Linked.Replay (program base) s (stageTrace s) (stageState s) := by
  refine stage_replay h.pc h.context.point.code h.context.point.exec ?_ h.context.read_pool
    h.context.order_words (h.context.write_slot 488 (by decide) (by decide))
  intro j hj
  have w := h.context.point.mul.window
  have fit := w.toSpace.slot 88 32 (by decide)
  have rd := w.input _ (fit.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ fit.1 j hj))
  simpa [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Source.address,Source.base,
    Source.off,slotAt,Nat.mod_one] using rd

theorem DrawStart.same_stage {d₂ e₂ z₂} (h : DrawStart base s d e z) (g : DrawStart base t d₂ e₂ z₂)
    (stack : s.reg 2 = t.reg 2) (pool : s.reg 25 = t.reg 25) :
    stageTrace s = stageTrace t := by
  exact stage_public (h.pc.trans g.pc.symm) stack pool h.context.order_words g.context.order_words

theorem DrawStart.effect (h : DrawStart base s d e z) : CandidateReady s (stageState s) :=
  stage_effect s h.context.order_words

theorem DrawStart.update (h : DrawStart base s d e z) :
    BufferUpdate s.mem (stageState s).mem (s.reg 2) 992 488 32 := by
  have space := h.context.data.shape.space
  apply BufferUpdate.child space (by decide) (link := 0) (bytes := 0) (by decide)
  intro p _ outside _
  exact h.effect.stored.outside p
    (Crypto.ARM64.Imported.caller_outside_delta _ (space.slot 488 32 (by decide)).1 p outside)

theorem DrawStart.retained (h : DrawStart base s d e z) :
    SigningFrame (stageState s).mem (s.reg 2) d.val e.val := by
  apply h.frame.keep
  intro j inside
  exact h.update.local_byte j (by omega) (by omega)

theorem DrawStart.multiply (h : DrawStart base s d e z) :
    GeneratorStart base (stageState s) (operand (nonceValue s)) := by
  have out := h.effect
  refine ⟨?_,?_,?_,?_⟩
  · rw [out.stack]
    exact h.context.point.transfer h.update.outside (linked_window h.replay h.context.point.mul.window)
  · rw [out.pc,h.pc,BitVec.add_assoc]
    rfl
  · rw [out.stack]
    exact h.retained.constants
  · rw [out.stack]
    exact out.stored.value

end Crypto.Secp256k1.Sign.RISCV64
