import Proofs.Secp256k1Sign.X86SlotAccess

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
attribute [local irreducible] runOps parentTrace scalarStep initialCells generatorX scalarCalls

def reducedState (s : Cpu) := runOps residueCode s
def residueTrace (s : Cpu) := parentTrace residueCode s

structure ResidueStart (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (nonce : Nat) : Prop where
  context : ScalarContext os base a (s.regs.get .rsp) (s.regs.get .r15) s
  pc : s.rip = base + 0x589#64
  live : s.ms = none
  flag : s.regs.get .rbp = bit64 (valid nonce)

variable {os base a other nonce} {s t : Cpu}

theorem ResidueStart.input (h : ResidueStart os base a s nonce) : ResidueInput s (valid nonce) :=
  ⟨h.live,h.context.order_words,h.flag⟩

theorem ResidueStart.replay (h : ResidueStart os base a s nonce) :
    Crypto.X86_64.Linked.LinkedReplay (family os base) a s (residueTrace s) (reducedState s) :=
  residue_replay h.pc h.context.point.code h.input
    (h.context.read_slot 712 (by decide)) h.context.read_pool (h.context.write_slot 776 (by decide))

theorem ResidueStart.paired {nonce₂} (h : ResidueStart os base a s nonce)
    (k : ResidueStart os base other t nonce₂)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15) :
    residueTrace s = residueTrace t := by
  exact residue_public h.input k.input (h.pc.trans k.pc.symm) stack pool

theorem ResidueStart.effect (h : ResidueStart os base a s nonce) :
    ResidueResult s (reducedState s) (valid nonce) := residue_effect h.input

theorem ResidueStart.update (h : ResidueStart os base a s nonce) :
    BufferUpdate (byteView s.mem) (byteView (reducedState s).mem) (s.regs.get .rsp) 920 776 32 := by
  have space := h.context.data.shape.space
  apply BufferUpdate.child space (by decide) (link := 0) (bytes := 0) (by decide)
  intro p _ outside _
  exact h.effect.slot.outside p
    (Crypto.ARM64.Imported.caller_outside_delta _ (space.slot 776 32 (by decide)).1 p outside)

def scalarInputs (s : Cpu) (d e : Fn) (nonce : Nat) :=
  initialCells ((xWords s).value % order) d.val e.val (operand nonce).val
    (valuesAt (byteView (reducedState s).mem) (s.regs.get .rsp))

theorem ResidueStart.cursor {d e : Fn} (h : ResidueStart os base a s nonce)
    (frame : SigningFrame (byteView s.mem) (s.regs.get .rsp) d.val e.val)
    (key : valuesAt (byteView s.mem) (s.regs.get .rsp) .k = (operand nonce).val) :
    ScalarCursor os base a 0 (reducedState s) (scalarInputs s d e nonce) := by
  have out := h.effect
  have memory := h.update
  refine ⟨?_,?_,out.live,?_⟩
  · rw [out.stack,out.pool]
    exact h.context.transfer memory.outside
  · rw [out.pc,h.pc,BitVec.add_assoc]
    rfl
  · rw [out.stack]
    have keep : valuesAt (byteView (reducedState s).mem) (s.regs.get .rsp) .k = (operand nonce).val :=
      (congrArg Words.value (memory.word 488 (by decide) (by decide))).trans key
    exact ScalarState.initial (memory.signing (by decide) frame) keep out.slot.value
      d.isLt e.isLt (operand nonce).isLt (Nat.mod_lt _ (by decide : 0 < order))

end Crypto.Secp256k1.Sign.X86_64
