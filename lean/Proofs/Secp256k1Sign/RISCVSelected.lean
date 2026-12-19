import Proofs.Secp256k1Sign.RISCVChoose
import Proofs.Secp256k1Sign.ChoiceWrite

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
attribute [local irreducible] packedState pickedState copyState chooseTrace draw

structure ChoicePath (base : BitVec 64) (s : CPU) (value : Slots) (events : List (List Crypto.RISCV64.Access)) (t : CPU) : Prop where
  run : Crypto.RISCV64.Linked.Replay (program base) s events t
  bound : events.length ≤ 1024
  result : Committed s t value
  context : ScalarContext base (t.reg 2) (t.reg 25) t

variable {base nonce d e z point} {s t : CPU}

theorem Choose.ready (h : Choose base s d e nonce z point) :
    CopyReady (chosenState s) (eligible nonce point (sWords s) && !z.full) := by
  exact h.pick.ready

theorem Choose.copy_pc (h : Choose base s d e nonce z point) :
    (chosenState s).pc = base + 0x966#64 := h.position

theorem Choose.code (h : Choose base s d e nonce z point) :
    BoundCode base (chosenState s) := by
  refine ⟨h.replay.keeps_code h.context.point.code,h.replay.keeps_exec (r := ()) h.context.point.exec,?_,h.table⟩
  unfold frame
  rw [h.stack]
  rw [← Space.stack_zero]
  exact h.context.data.shape.space.aligned_stack 0 1120 (by decide) (by decide)

theorem Choose.permitted (h : Choose base s d e nonce z point) :
    CopyAccess (chosenState s) := by
  apply copy_grants
  rw [h.stack]
  exact linked_window h.replay h.context.point.mul.window

theorem Choose.finish {events} (h : Choose base s d e nonce z point)
    (path : Crypto.RISCV64.Linked.Replay (program base) (chosenState s) events (copyState (chosenState s) 8))
    (limit : events.length ≤ 512)
    (copied : CopyView (chosenState s) (copyState (chosenState s) 8) (eligible nonce point (sWords s) && !z.full) 8) :
    ChoicePath base s (z.merge (draw d e nonce)) (chooseTrace s ++ events) (copyState (chosenState s) 8) := by
  have effect := commit_selection h.slots h.value h.signature h.input h.pack h.pick copied
  have run := h.replay.append path
  have write : ChoiceWrite s.mem (copyState (chosenState s) 8).mem (s.reg 2) 992 :=
    ⟨h.context.data.shape.space,effect.outside⟩
  have cost : (chooseTrace s).length ≤ 512 := by
    simp only [chooseTrace,PointMul.RISCV64.observations_length]
    decide +kernel
  refine ⟨run,by rw [List.length_append]; omega,effect,?_⟩
  rw [effect.stack,effect.pool]
  exact h.context.transfer write.stable (linked_window run h.context.point.mul.window)

theorem Choose.execute_pair {d₂ e₂ nonce₂ z₂ point₂} (h : Choose base s d e nonce z point)
    (g : Choose base t d₂ e₂ nonce₂ z₂ point₂)
    (stack : s.reg 2 = t.reg 2) :
    ∃ u w events, ChoicePath base s (z.merge (draw d e nonce)) events u ∧
      ChoicePath base t (z₂.merge (draw d₂ e₂ nonce₂)) events w := by
  obtain ⟨ev,l,k,bound,left,right⟩ := linked_copy_pair h.ready g.ready h.copy_pc g.copy_pc
    (h.stack.trans (stack.trans g.stack.symm)) h.code g.code h.permitted g.permitted
  refine ⟨_,copyState (chosenState t) 8,_,h.finish l bound left,?_⟩
  rw [h.paired g stack]
  exact g.finish k bound right

theorem ChoicePath.write {events value} (h : ChoicePath base s value events t) :
    ChoiceWrite s.mem t.mem (s.reg 2) 992 :=
  ⟨h.result.stack ▸ h.context.data.shape.space,h.result.outside⟩

end Crypto.Secp256k1.Sign.RISCV64
