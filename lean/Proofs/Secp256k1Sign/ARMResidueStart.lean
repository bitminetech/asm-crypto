import Proofs.Secp256k1Sign.ARMSlotAccess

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
attribute [local irreducible] runDecoded decodedEvents scalarStep initialCells generatorX scalarCalls

def reducedState (s : State) := runDecoded residueCode s
def residueTrace (s : State) := decodedEvents residueCode s

structure ResidueStart (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) (nonce : Nat) : Prop where
  context : ScalarContext os base (s.sp) (s.readReg64 .x26) s
  pc : s.pc = base + 0x38c#64
  live : s.status = .Running
  ptr : s.readReg64 .x19 = s.sp + 776#64
  flag : s.readReg64 .x22 = bit64 (valid nonce)

variable {os base nonce} {s t : State}

theorem ResidueStart.input (h : ResidueStart os base s nonce) : ResidueInput s (valid nonce) :=
  ⟨⟨h.live,h.context.read_pool,h.context.order_words⟩,h.context.read_slot 712 (by decide),h.ptr,
    h.context.write_slot 776 (by decide),h.flag⟩

theorem ResidueStart.replay (h : ResidueStart os base s nonce) :
    Crypto.ARM64.Linked.LinkedExecution (program os base) s (residueTrace s) (reducedState s) :=
  residue_replay h.pc h.context.point.code h.input

theorem ResidueStart.paired {nonce₂} (h : ResidueStart os base s nonce)
    (k : ResidueStart os base t nonce₂)
    (stack : s.sp = t.sp) (pool : s.readReg64 .x26 = t.readReg64 .x26) :
    residueTrace s = residueTrace t := by
  apply residue_public h.input k.input
  refine ⟨h.pc.trans k.pc.symm,stack,?_⟩
  intro reg member
  simp only [List.mem_singleton] at member
  subst reg
  exact pool

theorem ResidueStart.effect (h : ResidueStart os base s nonce) :
    ResidueResult s (reducedState s) (valid nonce) := residue_effect h.input

theorem ResidueStart.update (h : ResidueStart os base s nonce) :
    BufferUpdate s.mem (reducedState s).mem (s.sp) 928 776 32 := by
  have space := h.context.data.shape.space
  apply BufferUpdate.child space (by decide) (link := 0) (bytes := 0) (by decide)
  intro p _ outside _
  exact h.effect.slot.outside p
    (Crypto.ARM64.Imported.caller_outside_delta _ (space.slot 776 32 (by decide)).1 p outside)

def scalarInputs (s : State) (d e : Fn) (nonce : Nat) :=
  initialCells ((xWords s).value % order) d.val e.val (operand nonce).val
    (valuesAt (reducedState s).mem (s.sp))

theorem ResidueStart.cursor {d e : Fn} (h : ResidueStart os base s nonce)
    (frame : SigningFrame s.mem (s.sp) d.val e.val)
    (key : valuesAt s.mem (s.sp) .k = (operand nonce).val) :
    ScalarCursor os base 0 (reducedState s) (scalarInputs s d e nonce) := by
  have out := h.effect
  have memory := h.update
  refine ⟨?_,?_,out.live,?_⟩
  · have pool : (reducedState s).readReg64 .x26 = s.readReg64 .x26 :=
      out.saved 26 (by decide) (by decide) (by decide) (by decide)
    rw [out.stack,pool]
    exact h.context.transfer memory.outside (h.context.point.mul.window.keep (linked_grants h.replay))
  · rw [out.pc,h.pc,BitVec.add_assoc]
    rfl
  · rw [out.stack]
    have keep : valuesAt (reducedState s).mem (s.sp) .k = (operand nonce).val :=
      (congrArg Words.value (memory.word 488 (by decide) (by decide))).trans key
    exact ScalarState.initial (memory.signing (by decide) frame) keep out.slot.value
      d.isLt e.isLt (operand nonce).isLt (Nat.mod_lt _ (by decide : 0 < order))

end Crypto.Secp256k1.Sign.ARM64
