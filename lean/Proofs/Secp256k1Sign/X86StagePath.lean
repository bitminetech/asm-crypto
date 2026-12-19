import Proofs.Secp256k1Sign.X86Selected
import Proofs.Secp256k1Sign.X86Generator

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Authority)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace)
open Crypto.P256.ModAdd (Words)
open PublicKey (orderWords orderWords_value valid)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] runOps parentTrace generatorX scalarCalls eligible operand nonceValue

def stageState (s : Cpu) := runOps stageCode s
def stageTrace (s : Cpu) := parentTrace stageCode s

structure DrawStart (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (d e : Fn) (z : Slots) : Prop where
  context : ScalarContext os base a (s.regs.get .rsp) (s.regs.get .r15) s
  pc : s.rip = base + 0x4ce#64
  live : s.ms = none
  frame : SigningFrame (byteView s.mem) (s.regs.get .rsp) d.val e.val
  slots : SlotsAt (byteView s.mem) (s.regs.get .rsp) z
  winner : s.regs.get .r12 = bit64 z.full
  target : canonical (base + 0x784#64) = true

variable {os base a other d e z} {s t : Cpu}

theorem DrawStart.replay (h : DrawStart os base a s d e z) :
    Crypto.X86_64.Linked.LinkedReplay (family os base) a s (stageTrace s) (stageState s) :=
  stage_replay h.pc h.context.point.code h.live h.context.order_words
    (h.context.read_slot 88 (by decide)) h.context.read_pool (h.context.write_slot 488 (by decide))

theorem DrawStart.same_stage {d₂ e₂ z₂} (h : DrawStart os base a s d e z) (g : DrawStart os base other t d₂ e₂ z₂)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15) :
    stageTrace s = stageTrace t := by
  exact stage_public (h.pc.trans g.pc.symm) stack pool h.live g.live h.context.order_words g.context.order_words

theorem DrawStart.effect (h : DrawStart os base a s d e z) : CandidateReady s (stageState s) :=
  stage_effect s h.live h.context.order_words

theorem DrawStart.update (h : DrawStart os base a s d e z) :
    BufferUpdate (byteView s.mem) (byteView (stageState s).mem) (s.regs.get .rsp) 920 488 32 := by
  have space := h.context.data.shape.space
  apply BufferUpdate.child space (by decide) (link := 0) (bytes := 0) (by decide)
  intro p _ outside _
  exact h.effect.stored.outside p
    (Crypto.ARM64.Imported.caller_outside_delta _ (space.slot 488 32 (by decide)).1 p outside)

theorem DrawStart.retained (h : DrawStart os base a s d e z) :
    SigningFrame (byteView (stageState s).mem) (s.regs.get .rsp) d.val e.val := by
  apply h.frame.keep
  intro j inside
  exact h.update.local_byte j (by omega) (by omega)

theorem DrawStart.multiply (h : DrawStart os base a s d e z) :
    GeneratorStart os base a (stageState s) (operand (nonceValue s)) := by
  have out := h.effect
  refine ⟨?_,?_,out.live,?_,?_⟩
  · rw [out.stack]
    exact h.context.point.transfer h.update.outside
  · rw [out.pc,h.pc,BitVec.add_assoc]
    rfl
  · rw [out.stack]
    exact h.retained.constants
  · rw [out.stack]
    exact out.stored.value

end Crypto.Secp256k1.Sign.X86_64
