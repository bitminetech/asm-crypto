import Proofs.Secp256k1Sign.ARMSelected
import Proofs.Secp256k1Sign.ARMGenerator

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open ECDH.ARM64 (Reads)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.P256.ModAdd (Words)
open PublicKey (orderWords orderWords_value valid)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] runDecoded decodedEvents generatorX scalarCalls eligible operand nonceValue

def stageState (s : State) := runDecoded stageCode s
def stageTrace (s : State) := decodedEvents stageCode s

structure DrawStart (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) (d e : Fn) (z : Slots) : Prop where
  context : ScalarContext os base (s.sp) (s.readReg64 .x26) s
  pc : s.pc = base + 0x308#64
  live : s.status = .Running
  frame : SigningFrame s.mem (s.sp) d.val e.val
  slots : SlotsAt s.mem (s.sp) z
  winner : s.readReg64 .x23 = bit64 z.full

variable {os base d e z} {s t : State}

theorem DrawStart.ready (h : DrawStart os base s d e z) : Ready s :=
  ⟨h.live,h.context.read_pool,h.context.order_words⟩

theorem DrawStart.replay (h : DrawStart os base s d e z) :
    Crypto.ARM64.Linked.LinkedExecution (program os base) s (stageTrace s) (stageState s) :=
  stage_replay h.pc h.context.point.code h.ready
    (h.context.read_slot 88 (by decide)) (h.context.write_slot 488 (by decide))

theorem DrawStart.same_stage {d₂ e₂ z₂} (h : DrawStart os base s d e z) (g : DrawStart os base t d₂ e₂ z₂)
    (stack : s.sp = t.sp) (pool : s.readReg64 .x26 = t.readReg64 .x26) :
    stageTrace s = stageTrace t := by
  refine stage_public ⟨h.pc.trans g.pc.symm,stack,?_⟩ h.ready g.ready
    (h.context.read_slot 88 (by decide)) (g.context.read_slot 88 (by decide))
    (h.context.write_slot 488 (by decide)) (g.context.write_slot 488 (by decide))
  intro reg member
  simp only [List.mem_singleton] at member
  subst reg
  exact pool

theorem DrawStart.effect (h : DrawStart os base s d e z) : CandidateReady s (stageState s) :=
  stage_effect s h.ready (h.context.read_slot 88 (by decide)) (h.context.write_slot 488 (by decide))

theorem DrawStart.update (h : DrawStart os base s d e z) :
    BufferUpdate s.mem (stageState s).mem (s.sp) 928 488 32 := by
  have space := h.context.data.shape.space
  apply BufferUpdate.child space (by decide) (link := 0) (bytes := 0) (by decide)
  intro p _ outside _
  exact h.effect.stored.outside p
    (Crypto.ARM64.Imported.caller_outside_delta _ (space.slot 488 32 (by decide)).1 p outside)

theorem DrawStart.retained (h : DrawStart os base s d e z) :
    SigningFrame (stageState s).mem (s.sp) d.val e.val := by
  apply h.frame.keep
  intro j inside
  exact h.update.local_byte j (by omega) (by omega)

theorem DrawStart.multiply (h : DrawStart os base s d e z) :
    GeneratorStart os base (stageState s) (operand (nonceValue s)) := by
  have out := h.effect
  refine ⟨?_,?_,out.live,?_,?_⟩
  · rw [out.stack]
    exact h.context.point.transfer h.update.outside (h.context.point.mul.window.keep (linked_grants h.replay))
  · rw [out.pc,h.pc,BitVec.add_assoc]
    rfl
  · rw [out.stack]
    exact h.retained.constants
  · rw [out.stack]
    exact out.stored.value

end Crypto.Secp256k1.Sign.ARM64
