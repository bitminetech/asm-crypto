import Proofs.Secp256k1Sign.RISCVCalculation
import Proofs.Secp256k1Sign.RISCVChoiceReplay
import Proofs.Secp256k1Sign.RISCVCopyLinked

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
attribute [local irreducible] runOps observations generatorX scalarCalls eligible

theorem copy_grants {s : CPU} (w : NativeWindow s.mem (s.reg 2) 992) :
    CopyAccess s := by
  have src := (w.permit (w.toSpace.slot 712 64 (by decide))).1
  have dst := w.permit (w.toSpace.slot 128 64 (by decide))
  constructor <;> intro i hi
  · exact PointAdd.RISCV64.read64_granted _ _ dst.1 (w.toSpace.slot_align _ _ (by decide)) (8 * i) (by omega)
      (by change 8 * i + 8 ≤ 64; omega)
  · exact PointAdd.RISCV64.read64_granted _ _ src (w.toSpace.slot_align _ _ (by decide)) (8 * i) (by omega)
      (by change 8 * i + 8 ≤ 64; omega)
  · exact PointAdd.RISCV64.write64_granted _ _ dst.2 (w.toSpace.slot_align _ _ (by decide)) (8 * i) (by omega)
      (by change 8 * i + 8 ≤ 64; omega)

def packedState (s : CPU) := runOps packCode s
def pickedState (s : CPU) := runOps selectCode (packedState s)
def chosenState (s : CPU) := pickedState s
def chooseTrace (s : CPU) := observations packAndSelect s

structure Choose (base : BitVec 64) (s : CPU) (d e : Fn) (nonce : Nat) (z : Slots) (point : Words) : Prop where
  context : ScalarContext base (s.reg 2) (s.reg 25) s
  pc : s.pc = base + BitVec.ofNat 64 (scalarPC 9)
  flags : SelectionInput s z.full (valid nonce) (nonzero (reduceOrder point))
  slots : SlotsAt s.mem (s.reg 2) z
  value : point.value = generatorX (operand nonce)
  signature : (sWords s).value = scalarCalls (point.value % order) d.val e.val (operand nonce).val
  input : (readLimbs s.mem (s.reg 2 + 712#64)).value = point.value
  table : (orderPool base).base.toNat % 8 = 0

variable {base nonce d e z point} {s t : CPU}

theorem Choose.pack (_h : Choose base s d e nonce z point) : Packed s (packedState s) :=
  pack_effect s

theorem Choose.pick (h : Choose base s d e nonce z point) :
    SelectionResult (packedState s) (pickedState s) z.full (eligible nonce point (sWords s)) :=
  candidate_choice h.flags h.pack

theorem Choose.position (h : Choose base s d e nonce z point) :
    (pickedState s).pc = base + 0x966#64 := by
  rw [h.pick.pc,h.pack.pc,h.pc,BitVec.add_assoc,BitVec.add_assoc]
  rfl

theorem Choose.first (h : Choose base s d e nonce z point) :
    Crypto.RISCV64.Linked.Replay (program base) s (observations packAndSelect s) (pickedState s) := by
  have run := choice_replay h.flags h.pc h.context.point.code h.context.point.exec
    (h.context.read_slot 808 (by decide) (by decide)) (h.context.write_slot 744 (by decide) (by decide))
  have eq : runOps packAndSelect s = pickedState s := by
    rw [packAndSelect,run_append]
    rfl
  rw [eq] at run
  exact run

theorem Choose.replay (h : Choose base s d e nonce z point) :
    Crypto.RISCV64.Linked.Replay (program base) s (chooseTrace s) (chosenState s) := h.first

theorem Choose.stack (h : Choose base s d e nonce z point) : (chosenState s).reg 2 = s.reg 2 :=
  h.pick.stack.trans h.pack.stack

theorem Choose.paired {d₂ e₂ nonce₂ z₂ point₂} (h : Choose base s d e nonce z point)
    (g : Choose base t d₂ e₂ nonce₂ z₂ point₂)
    (stack : s.reg 2 = t.reg 2) :
    chooseTrace s = chooseTrace t := by
  exact choice_public (h.pc.trans g.pc.symm) stack

end Crypto.Secp256k1.Sign.RISCV64
