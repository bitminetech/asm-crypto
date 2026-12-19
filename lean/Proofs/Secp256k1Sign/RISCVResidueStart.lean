import Proofs.Secp256k1Sign.RISCVSlotAccess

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
attribute [local irreducible] runOps observations scalarStep initialCells generatorX scalarCalls

def reducedState (s : CPU) := runOps residueCode s
def residueTrace (s : CPU) := observations residueCode s

structure ResidueStart (base : BitVec 64) (s : CPU) (nonce : Nat) : Prop where
  context : ScalarContext base (s.reg 2) (s.reg 25) s
  pc : s.pc = base + 0x7f2#64
  flag : s.reg 22 = bit64 (valid nonce)

variable {base nonce} {s t : CPU}

theorem ResidueStart.input (h : ResidueStart base s nonce) : ResidueInput s (valid nonce) :=
  ⟨h.context.order_words,h.flag⟩

theorem ResidueStart.replay (h : ResidueStart base s nonce) :
    Crypto.RISCV64.Linked.Replay (program base) s (residueTrace s) (reducedState s) :=
  residue_replay h.pc h.context.point.code h.context.point.exec
    (h.context.read_slot 712 (by decide) (by decide)) h.context.read_pool h.input
    (h.context.write_slot 776 (by decide) (by decide))

theorem ResidueStart.paired {nonce₂} (h : ResidueStart base s nonce)
    (k : ResidueStart base t nonce₂)
    (stack : s.reg 2 = t.reg 2) (pool : s.reg 25 = t.reg 25) :
    residueTrace s = residueTrace t := by
  exact residue_public h.input k.input (h.pc.trans k.pc.symm) stack pool

theorem ResidueStart.effect (h : ResidueStart base s nonce) :
    ResidueResult s (reducedState s) (valid nonce) := residue_effect h.input

theorem ResidueStart.update (h : ResidueStart base s nonce) :
    BufferUpdate s.mem (reducedState s).mem (s.reg 2) 992 776 32 := by
  have space := h.context.data.shape.space
  apply BufferUpdate.child space (by decide) (link := 0) (bytes := 0) (by decide)
  intro p _ outside _
  exact h.effect.slot.outside p
    (Crypto.ARM64.Imported.caller_outside_delta _ (space.slot 776 32 (by decide)).1 p outside)

def scalarInputs (s : CPU) (d e : Fn) (nonce : Nat) :=
  initialCells ((xWords s).value % order) d.val e.val (operand nonce).val
    (valuesAt (reducedState s).mem (s.reg 2))

theorem ResidueStart.cursor {d e : Fn} (h : ResidueStart base s nonce)
    (frame : SigningFrame s.mem (s.reg 2) d.val e.val)
    (key : valuesAt s.mem (s.reg 2) .k = (operand nonce).val) :
    ScalarCursor base 0 (reducedState s) (scalarInputs s d e nonce) := by
  have out := h.effect
  have memory := h.update
  refine ⟨?_,?_,?_⟩
  · rw [out.stack,out.pool]
    exact h.context.transfer memory.outside (linked_window h.replay h.context.point.mul.window)
  · rw [out.pc,h.pc,BitVec.add_assoc]
    rfl
  · rw [out.stack]
    have keep : valuesAt (reducedState s).mem (s.reg 2) .k = (operand nonce).val :=
      (congrArg Words.value (memory.word 488 (by decide) (by decide))).trans key
    exact ScalarState.initial (memory.signing (by decide) frame) keep out.slot.value
      d.isLt e.isLt (operand nonce).isLt (Nat.mod_lt _ (by decide : 0 < order))

end Crypto.Secp256k1.Sign.RISCV64
