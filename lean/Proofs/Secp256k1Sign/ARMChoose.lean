import Proofs.Secp256k1Sign.ARMCalculation
import Proofs.Secp256k1Sign.ARMChoiceReplay
import Proofs.Secp256k1Sign.ARMCopyLinked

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
attribute [local irreducible] runDecoded decodedEvents generatorX scalarCalls eligible

theorem copy_grants {s : State} (w : NativeWindow s.mem (s.sp) 928) :
    ∀ i < 8, CanCopy s.mem s.sp i := by
  have src := (w.permit (w.toSpace.slot 712 64 (by decide))).1
  have dst := w.permit (w.toSpace.slot 128 64 (by decide))
  intro i hi
  exact ⟨Crypto.ARM64.Imported.caller_region_read _ _ src.valid src.read (8 * i) 8 (by change 8 * i + 8 ≤ 64; omega),
    Crypto.ARM64.Imported.caller_region_read _ _ dst.1.valid dst.1.read (8 * i) 8 (by change 8 * i + 8 ≤ 64; omega),
    Crypto.ARM64.Imported.caller_region_write _ _ dst.2.valid dst.2.write (8 * i) 8 (by change 8 * i + 8 ≤ 64; omega)⟩

def packedState (s : State) := runDecoded packCode s
def pickedState (s : State) := runDecoded selectCode (packedState s)
def chosenState (s : State) := runDecoded copyStart (pickedState s)
def chooseTrace (s : State) := decodedEvents packAndSelect s ++ decodedEvents copyStart (pickedState s)

structure Choose (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) (d e : Fn) (nonce : Nat) (z : Slots) (point : Words) : Prop where
  context : ScalarContext os base (s.sp) (s.readReg64 .x26) s
  pc : s.pc = base + BitVec.ofNat 64 (scalarPC 9)
  flags : SelectionInput s z.full (valid nonce) (nonzero (reduceOrder point))
  slots : SlotsAt s.mem (s.sp) z
  value : point.value = generatorX (operand nonce)
  signature : (sWords s).value = scalarCalls (point.value % order) d.val e.val (operand nonce).val
  input : (readLimbs s.mem (s.sp + 712#64)).value = point.value

variable {os base nonce d e z point} {s t : State}

theorem Choose.pack (h : Choose os base s d e nonce z point) : Packed s (packedState s) :=
  pack_effect s h.flags.live (h.context.read_slot 808 (by decide)) (h.context.write_slot 744 (by decide))

theorem Choose.pick (h : Choose os base s d e nonce z point) :
    SelectionResult (packedState s) (pickedState s) z.full (eligible nonce point (sWords s)) :=
  candidate_choice h.flags h.pack

theorem Choose.position (h : Choose os base s d e nonce z point) :
    (pickedState s).pc = base + 0x4c4#64 := by
  rw [h.pick.pc,h.pack.pc,h.pc,BitVec.add_assoc,BitVec.add_assoc]
  rfl

theorem Choose.first (h : Choose os base s d e nonce z point) :
    Crypto.ARM64.Linked.LinkedExecution (program os base) s (decodedEvents packAndSelect s) (pickedState s) := by
  have run := choice_replay h.flags h.pc h.context.point.code
    (h.context.read_slot 808 (by decide)) (h.context.write_slot 744 (by decide))
  have eq : runDecoded packAndSelect s = pickedState s := by
    rw [packAndSelect,ECDH.ARM64.run_append]
    rfl
  rw [eq] at run
  exact run

theorem Choose.replay (h : Choose os base s d e nonce z point) :
    Crypto.ARM64.Linked.LinkedExecution (program os base) s (chooseTrace s) (chosenState s) := by
  have path := h.first
  have keep := path.keeps_code h.context.point.code
  exact path.append (copy_start_replay h.position keep h.pick.live)

theorem Choose.start (_h : Choose os base s d e nonce z point) : CopyStarted (pickedState s) (chosenState s) :=
  copy_start_effect _

theorem Choose.stack (h : Choose os base s d e nonce z point) : (chosenState s).sp = s.sp :=
  h.start.stack.trans (h.pick.stack.trans h.pack.stack)

theorem Choose.paired {d₂ e₂ nonce₂ z₂ point₂} (h : Choose os base s d e nonce z point)
    (g : Choose os base t d₂ e₂ nonce₂ z₂ point₂)
    (stack : s.sp = t.sp) (pool : s.readReg64 .x26 = t.readReg64 .x26) :
    chooseTrace s = chooseTrace t := by
  apply congrArg₂ List.append
  · refine choice_public ⟨h.pc.trans g.pc.symm,stack,?_⟩ h.flags.live g.flags.live
      (h.context.read_slot 808 (by decide)) (g.context.read_slot 808 (by decide))
      (h.context.write_slot 744 (by decide)) (g.context.write_slot 744 (by decide))
    intro reg member
    simp only [List.mem_singleton] at member
    subst reg
    exact pool
  · exact copy_start_public (h.position.trans g.position.symm)
      (by rw [h.pick.stack,g.pick.stack,h.pack.stack,g.pack.stack,stack])

end Crypto.Secp256k1.Sign.ARM64
