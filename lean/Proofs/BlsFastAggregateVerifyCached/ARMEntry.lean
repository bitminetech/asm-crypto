import Proofs.BlsFastAggregateVerifyCached.Effect
import Proofs.BlsFastAggregateVerifyCached.ARMSaved
import Proofs.BlsFastAggregateVerifyCached.ARMHeaderReplay
import Proofs.BlsHashToG2Point.ARMInitial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}


structure Entry (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : State) : Prop where
  inputs : Space l (stack a) msg dst
  stackAligned : (stack a).sp.toNat % 8 = 0
  data : Contents l msg dst (memory a)
  msgRead : a.mem.canRead (msg.region.base+16#64) 8 = true
  sizeRead : a.mem.canRead l.scratch.base 8 = true
  regs : EntryRegs l msg base a
  aligned : a.spAligned = true
  frame : (a.sp - 96#64) &&& 15#64 = 0#64
  save : ∀ i : Fin 12, a.mem.canWrite (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  read : ∀ i : Fin 12, a.mem.canRead (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → (imageAt base .wrapper).CodeLoaded s.mem

theorem Entry.capture (p : Entry l msg dst base a) : CaptureFacts a (start a) :=
  capture_effect a p.aligned p.frame p.save

theorem Entry.effect (p : Entry l msg dst base a) : Frame (stack a) (memory a) (memory (start a)) :=
  saved_frame p.inputs.room p.capture

def checked (a : State) := afterGate (start a)

variable (p : Entry l msg dst base a)
include p

theorem Entry.at_gate : (start a).pc = base + 32#64 := by
  rw [p.capture.pc,p.regs.pc]

theorem Entry.header : Wrapper.HeaderAccess (start a) := by
  have keep := p.effect.access
  constructor
  · rw [p.capture.message,p.regs.message];exact keep.reads _ _ p.msgRead
  · rw [p.capture.work,p.regs.work];exact keep.reads _ _ p.sizeRead

theorem Entry.shorter_iff :
    (capacity (start a)).toNat < (needed (start a)).toNat ↔ ¬l.fits := by
  have d := p.effect.saved p.inputs p.data
  unfold capacity needed
  rw [p.capture.message,p.regs.message,p.capture.work,p.regs.work]
  exact shorter p.inputs.valid d.capacity d.needed

theorem Entry.small_pc (small : ¬l.fits) :
    (checked a).pc = base + BitVec.ofNat 64 700 := by
  simp only [checked,afterGate,if_pos (p.shorter_iff.mpr small),p.at_gate,BitVec.add_assoc]
  rfl

theorem Entry.next_pc (fit : l.fits) :
    (checked a).pc = base + BitVec.ofNat 64 56 := by
  have enough := mt p.shorter_iff.mp (not_not.mpr fit)
  simp only [checked,afterGate,if_neg enough,p.at_gate,BitVec.add_assoc]
  rfl

omit p in
theorem after_memory (s : State) : memory (afterGate s) = memory s := rfl

theorem Entry.frame_checked : Frame (stack a) (memory a) (memory (checked a)) := by
  rw [checked,after_memory]
  exact p.effect

#print axioms Entry.capture
#print axioms Entry.effect
#print axioms Entry.at_gate
#print axioms Entry.header
#print axioms Entry.shorter_iff
#print axioms Entry.small_pc
#print axioms Entry.next_pc
#print axioms after_memory
#print axioms Entry.frame_checked

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
