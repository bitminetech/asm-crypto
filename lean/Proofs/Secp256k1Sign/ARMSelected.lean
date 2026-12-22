import Proofs.Secp256k1Sign.ARMChoose
import Proofs.Secp256k1Sign.ChoiceWrite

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
attribute [local irreducible] packedState pickedState copyState chooseTrace draw

structure ChoicePath (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) (value : Slots) (events : List Crypto.ARM64.Imported.InstructionObservation) (t : State) : Prop where
  run : Crypto.ARM64.Linked.LinkedExecution (program os base) s events t
  bound : events.length ≤ 1024
  result : Committed s t value
  context : ScalarContext os base (t.sp) (t.readReg64 .x26) t

variable {os base nonce d e z point} {s t : State}

theorem Choose.ready (h : Choose os base s d e nonce z point) :
    CopyReady (chosenState s) (eligible nonce point (sWords s) && !z.full) := by
  apply candidate_copy h.pick
  have w := h.context.point.mul.window.keep (linked_grants h.first)
  rw [← h.pack.stack,← h.pick.stack] at w
  exact copy_grants w

theorem Choose.copy_pc (h : Choose os base s d e nonce z point) :
    (chosenState s).pc = base + 0x4d0#64 := by
  rw [h.start.pc,h.position,BitVec.add_assoc]
  rfl

theorem Choose.code (h : Choose os base s d e nonce z point) :
    (program os base ()).CodeLoaded (chosenState s).mem := by
  exact h.replay.keeps_code h.context.point.code

theorem Choose.permitted (h : Choose os base s d e nonce z point) :
    (chosenState s).status = .Running := by
  exact h.start.live.trans h.pick.live

theorem Choose.finish {events} (h : Choose os base s d e nonce z point)
    (path : Crypto.ARM64.Linked.LinkedExecution (program os base) (chosenState s) events (copyState (chosenState s) 8))
    (limit : events.length ≤ 512)
    (copied : CopyView (chosenState s) (copyState (chosenState s) 8) (eligible nonce point (sWords s) && !z.full) 8) :
    ChoicePath os base s (z.merge (draw d e nonce)) (chooseTrace s ++ events) (copyState (chosenState s) 8) := by
  have effect := commit_selection h.slots h.value h.signature h.input h.pack h.pick h.start copied
  have run := h.replay.append path
  have write : ChoiceWrite s.mem (copyState (chosenState s) 8).mem (s.sp) 928 :=
    ⟨h.context.data.shape.space,effect.outside⟩
  have cost : (chooseTrace s).length ≤ 512 := by
    simp only [chooseTrace,List.length_append,Crypto.HMACSHA256.ARM64.decodedEvents_length]
    decide +kernel
  refine ⟨run,by rw [List.length_append]; omega,effect,?_⟩
  rw [effect.stack,effect.pool]
  exact h.context.transfer write.stable (h.context.point.mul.window.keep (linked_grants run))

theorem Choose.execute_pair {d₂ e₂ nonce₂ z₂ point₂} (h : Choose os base s d e nonce z point)
    (g : Choose os base t d₂ e₂ nonce₂ z₂ point₂)
    (stack : s.sp = t.sp) (pool : s.readReg64 .x26 = t.readReg64 .x26) :
    ∃ u w events, ChoicePath os base s (z.merge (draw d e nonce)) events u ∧
      ChoicePath os base t (z₂.merge (draw d₂ e₂ nonce₂)) events w := by
  obtain ⟨ev,l,k,bound,left,right⟩ := linked_copy_pair h.ready g.ready h.copy_pc g.copy_pc
    (h.stack.trans (stack.trans g.stack.symm)) h.code g.code h.permitted g.permitted
  refine ⟨_,copyState (chosenState t) 8,_,h.finish l bound left,?_⟩
  rw [h.paired g stack pool]
  exact g.finish k bound right

theorem ChoicePath.write {events value} (h : ChoicePath os base s value events t) :
    ChoiceWrite s.mem t.mem (s.sp) 928 :=
  ⟨h.result.stack ▸ h.context.data.shape.space,h.result.outside⟩

end Crypto.Secp256k1.Sign.ARM64
