import Proofs.Secp256k1Sign.X86Choose
import Proofs.Secp256k1Sign.ChoiceWrite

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
attribute [local irreducible] runOps parentTrace generatorX scalarCalls eligible
attribute [local irreducible] packedState pickedState copyState chooseTrace draw

structure ChoicePath (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (value : Slots) (events : List Crypto.X86_64.Event) (t : Cpu) : Prop where
  run : Crypto.X86_64.Linked.LinkedReplay (family os base) a s events t
  bound : events.length ≤ 1024
  result : Committed s t value
  context : ScalarContext os base a (t.regs.get .rsp) (t.regs.get .r15) t

variable {os base a other nonce d e z point} {s t : Cpu}

theorem Choose.ready (h : Choose os base a s d e nonce z point) :
    CopyReady (chosenState s) (eligible nonce point (sWords s) && !z.full) := by
  apply candidate_copy h.pick
  rw [h.position,BitVec.add_assoc]
  exact h.target

theorem Choose.copy_pc (h : Choose os base a s d e nonce z point) :
    (chosenState s).rip = base + 0x784#64 := by
  rw [h.start.pc,h.position,BitVec.add_assoc]
  rfl

theorem Choose.code (h : Choose os base a s d e nonce z point) :
    BoundCode os base a (chosenState s) := by
  have c := h.context.point.code
  exact ⟨h.replay.keeps_code ⟨c.rights.code,c.rights.separate⟩ c.loaded,c.rights⟩

theorem Choose.permitted (h : Choose os base a s d e nonce z point) :
    CopyAccess a (chosenState s) := by
  apply copy_grants
  rw [h.stack]
  exact h.context.point.mul.window

theorem Choose.finish {events} (h : Choose os base a s d e nonce z point)
    (path : Crypto.X86_64.Linked.LinkedReplay (family os base) a (chosenState s) events (copyState (chosenState s) 8))
    (limit : events.length ≤ 512)
    (copied : CopyView (chosenState s) (copyState (chosenState s) 8) (eligible nonce point (sWords s) && !z.full) 8) :
    ChoicePath os base a s (z.merge (draw d e nonce)) (chooseTrace s ++ events) (copyState (chosenState s) 8) := by
  have effect := commit_selection h.slots h.value h.signature h.input h.pack h.pick h.start copied
  have run := h.replay.append path
  have write : ChoiceWrite (byteView s.mem) (byteView (copyState (chosenState s) 8).mem) (s.regs.get .rsp) 920 :=
    ⟨h.context.data.shape.space,effect.outside⟩
  have cost : (chooseTrace s).length ≤ 512 := by
    simp only [chooseTrace,List.length_append,ECDH.X86_64.parent_trace_length]
    decide +kernel
  refine ⟨run,by rw [List.length_append]; omega,effect,?_⟩
  rw [effect.stack,effect.pool]
  exact h.context.transfer write.stable

theorem Choose.execute_pair {d₂ e₂ nonce₂ z₂ point₂} (h : Choose os base a s d e nonce z point)
    (g : Choose os base other t d₂ e₂ nonce₂ z₂ point₂)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u w events, ChoicePath os base a s (z.merge (draw d e nonce)) events u ∧
      ChoicePath os base other t (z₂.merge (draw d₂ e₂ nonce₂)) events w := by
  obtain ⟨ev,l,k,bound,left,right⟩ := linked_copy_pair h.ready g.ready h.copy_pc g.copy_pc
    (h.stack.trans (stack.trans g.stack.symm)) h.code g.code h.permitted g.permitted
  refine ⟨_,copyState (chosenState t) 8,_,h.finish l bound left,?_⟩
  rw [h.paired g stack]
  exact g.finish k bound right

theorem ChoicePath.write {events value} (h : ChoicePath os base a s value events t) :
    ChoiceWrite (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) 920 :=
  ⟨h.result.stack ▸ h.context.data.shape.space,h.result.outside⟩

end Crypto.Secp256k1.Sign.X86_64
