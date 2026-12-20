import Proofs.KzgVerifyKzgProof.Header
import Proofs.KzgVerifyKzgProof.RISCVGateReplay
import Proofs.KzgVerifyKzgProof.RISCVSaved
import Proofs.BlsHashToG2Point.RISCVInitial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

structure Entry (l : Layout) (v : Input)
    (base : Addr) (a : CPU) : Prop where
  inputs : Space l v (stack a)
  stackAligned : (stack a).sp.toNat % 8 = 0
  data : Contents l v (memory a)
  headerRead : (Access.read l.work .double).permitted a.mem = true
  regs : EntryRegs l base a
  aligned : a.reg 1 &&& ~~~(1#64) = a.reg 1
  save : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack a 0 + savedOffset 0 slot) .double).permitted a.mem = true
  restore : ∀ slot ∈ frameSlots,
    (Access.read ((stack a).body + savedOffset 0 slot) .double).permitted a.mem = true
  image : ∀ s, Effect l v (stack a) (memory a) (memory s) → CodeLoadedAt base s
  code : ∀ s, Effect l v (stack a) (memory a) (memory s) → CodeGrants riscvInstructions base s

theorem Entry.capture (_p : Entry l v base a) : Captured a (start a) :=
  capture_effect a

theorem Entry.effect (p : Entry l v base a) : Trail l v (stack a) (memory a) (memory (start a)) :=
  saved_frame p.inputs p.capture

open Wrapper (moved)

def prepared (a : CPU) := moved (start a)
def testedA (a : CPU) := firstTest (prepared a)

variable (p : Entry l v base a)
include p
attribute [local irreducible] start

theorem Entry.prepared_pc : (prepared a).pc = base + 42#64 := by
  change (start a).pc + 14#64 = _
  rw [p.capture.pc,p.regs.pc,BitVec.add_assoc]
  rfl

theorem Entry.contents : Data l v (memory (prepared a)) :=
  p.effect.data p.inputs p.data.data

theorem Entry.settings : (prepared a).reg 9 = l.settings := by
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using p.capture.settings.trans p.regs.settings

theorem Entry.commitment : (prepared a).reg 18 = l.commitment := by
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using p.capture.commitment.trans p.regs.commitment

theorem Entry.z : (prepared a).reg 19 = l.z := by
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using p.capture.z.trans p.regs.z

theorem Entry.y : (prepared a).reg 20 = l.y := by
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using p.capture.y.trans p.regs.y

theorem Entry.proof : (prepared a).reg 21 = l.proof := by
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using p.capture.proof.trans p.regs.proof

theorem Entry.scratch : (prepared a).reg 22 = l.work := by
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using p.capture.scratch.trans p.regs.scratch

theorem Entry.valid : (prepared a).reg 23 = l.valid := by
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using p.capture.valid.trans p.regs.valid

theorem Entry.capacity : (firstCount (prepared a)).toNat = v.capacity := by
  unfold firstCount
  rw [p.scratch]
  exact p.effect.capacity p.inputs p.data

theorem Entry.first_pc : (testedA a).pc = base +
    (if required ≤ v.capacity then 60#64 else 162#64) := by
  have h := p.capacity
  simp only [testedA,firstTest,h,p.prepared_pc,required,BitVec.add_assoc,← Nat.not_le,ite_not]
  split <;> rfl

#print axioms Entry.capture
#print axioms Entry.effect
#print axioms Entry.prepared_pc
#print axioms Entry.contents
#print axioms Entry.settings
#print axioms Entry.commitment
#print axioms Entry.z
#print axioms Entry.y
#print axioms Entry.proof
#print axioms Entry.scratch
#print axioms Entry.valid
#print axioms Entry.capacity
#print axioms Entry.first_pc

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
