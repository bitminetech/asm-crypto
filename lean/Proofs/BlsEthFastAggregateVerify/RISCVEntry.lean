import Proofs.BlsEthFastAggregateVerify.RISCVDispatch
import Proofs.BlsEthFastAggregateVerify.RISCVReport
import Proofs.BlsHashToG2Point.RISCVInitial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : CPU}


structure Entry (l : Layout) (msg : Input l.child.hash l.msg) (dst : Input l.child.hash DST)
    (base : Addr) (a : CPU) : Prop where
  inputs : Space l (stack a) msg dst
  stackAligned : (stack a).sp.toNat % 8 = 0
  data : Contents l msg dst (memory a)
  countRead : (Access.read (l.key + 16#64) .double).permitted a.mem = true
  sigRead : ∀ (i : Nat) (w : Crypto.RISCV64.Width), i + w.bytes ≤ 96 → i % w.bytes = 0 →
    (Access.read (l.signature + BitVec.ofNat 64 i) w).permitted a.mem = true
  publish : (Access.write l.output .double).permitted a.mem = true
  msgRead : (Access.read (msg.region.base+16) .double).permitted a.mem = true
  sizeRead : (Access.read l.scratch.base .double).permitted a.mem = true
  regs : EntryRegs l msg base a
  aligned : a.reg 1 &&& ~~~(1#64) = a.reg 1
  save : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack a 0 + savedOffset 0 slot) .double).permitted a.mem = true
  restore : ∀ slot ∈ frameSlots,
    (Access.read ((stack a).body + savedOffset 0 slot) .double).permitted a.mem = true
  image : ∀ s, BlsFastVerify.Effect l.child (stack a) (memory a) (memory s) → CodeLoadedAt base s
  code : ∀ s, BlsFastVerify.Effect l.child (stack a) (memory a) (memory s) → CodeGrants riscvInstructions base s

theorem Entry.capture (_p : Entry l msg dst base a) : Captured a (start a) :=
  capture_effect a

theorem Entry.effect (p : Entry l msg dst base a) : Frame (stack a) (memory a) (memory (start a)) :=
  saved_frame p.inputs.room p.capture

attribute [local irreducible] start

def checked (a : CPU) := afterGate (start a)

variable (p : Entry l msg dst base a)
include p

theorem Entry.message : (start a).reg 11 = msg.region.base := p.capture.msg.trans p.regs.message

theorem Entry.work : (start a).reg 13 = l.scratch.base := p.capture.work.trans p.regs.work

theorem Entry.at_gate : (start a).pc = base + 28#64 := by
  rw [p.capture.pc,p.regs.pc]

theorem Entry.header : Wrapper.HeaderAccess (start a) := by
  have keep := p.effect.access
  constructor
  · apply retained_access keep;rw [p.message];exact p.msgRead
  · apply retained_access keep;rw [p.work];exact p.sizeRead

theorem Entry.shorter_iff :
    (capacity (start a)).toNat < (needed (start a)).toNat ↔ ¬l.fits := by
  have d := p.effect.saved p.inputs p.data
  unfold capacity needed
  rw [p.message,p.work]
  exact shorter p.inputs.valid d.capacity d.needed

theorem Entry.small_pc (small : ¬l.fits) :
    (checked a).pc = base + BitVec.ofNat 64 (reportOffset .insufficient) := by
  simp only [checked,afterGate,if_pos (p.shorter_iff.mpr small),p.at_gate,BitVec.add_assoc]
  rfl

theorem Entry.next_pc (fit : l.fits) :
    (checked a).pc = base + BitVec.ofNat 64 44 := by
  have enough := mt p.shorter_iff.mp (not_not.mpr fit)
  simp only [checked,afterGate,if_neg enough,p.at_gate,BitVec.add_assoc]
  rfl

theorem Entry.frame_checked : Frame (stack a) (memory a) (memory (checked a)) := p.effect

#print axioms Entry.message
#print axioms Entry.work
#print axioms Entry.capture
#print axioms Entry.effect
#print axioms Entry.at_gate
#print axioms Entry.header
#print axioms Entry.shorter_iff
#print axioms Entry.small_pc
#print axioms Entry.next_pc
#print axioms Entry.frame_checked

end Crypto.BlsEthFastAggregateVerify.RISCV64.Stages
