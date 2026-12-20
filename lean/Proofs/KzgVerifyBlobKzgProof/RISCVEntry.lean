import Proofs.KzgVerifyBlobKzgProof.Header
import Proofs.KzgVerifyBlobKzgProof.RISCVGateReplay
import Proofs.KzgVerifyBlobKzgProof.RISCVSaved

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages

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
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : CPU}

theorem retained_write_all {m n : Arm64.Memory} (r : Retained m n) (p : BitVec 64) (k : Nat) :
    n.canWrite p k = m.canWrite p k := by
  unfold Arm64.Memory.canWrite
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [Arm64.Memory.allPerm,r.perms,ih]

theorem retained_access {m n : Arm64.Memory} (r : Retained m n) (a : Access)
    (h : a.permitted m = true) : a.permitted n = true := by
  cases a with
  | read p w =>
    simp only [Access.permitted,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,r.reads p _ h.2⟩
  | write p w =>
    rw [Access.permitted,retained_write_all r]
    exact h
  | fetch p n =>
    rw [Access.permitted,Arm64.Memory.canExec,
      Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (congrFun r.perms)]
    exact h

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

theorem Entry.prepared_pc : (prepared a).pc = base + 40#64 := by
  change (start a).pc + 12#64 = _
  rw [p.capture.pc,p.regs.pc,BitVec.add_assoc]
  rfl

theorem Entry.contents : Data l v (memory (prepared a)) :=
  p.effect.data p.inputs p.data.data

theorem Entry.settings : (prepared a).reg 9 = l.settings := by
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using p.capture.settings.trans p.regs.settings

theorem Entry.blob : (prepared a).reg 18 = l.blob := by
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using p.capture.blob.trans p.regs.blob

theorem Entry.commitment : (prepared a).reg 19 = l.commitment := by
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using p.capture.commitment.trans p.regs.commitment

theorem Entry.proof : (prepared a).reg 20 = l.proof := by
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using p.capture.proof.trans p.regs.proof

theorem Entry.scratch : (prepared a).reg 21 = l.work := by
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using p.capture.scratch.trans p.regs.scratch

theorem Entry.valid : (prepared a).reg 22 = l.valid := by
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using p.capture.valid.trans p.regs.valid

theorem Entry.capacity : (firstCount (prepared a)).toNat = v.capacity := by
  unfold firstCount
  rw [p.scratch]
  exact p.effect.capacity p.inputs p.data

theorem Entry.first_pc : (testedA a).pc = base +
    (if required ≤ v.capacity then 52#64 else 224#64) := by
  have h := p.capacity
  simp only [testedA,firstTest,h,p.prepared_pc,required,BitVec.add_assoc,← Nat.not_le,ite_not]
  split <;> rfl

#print axioms retained_write_all
#print axioms retained_access
#print axioms Entry.capture
#print axioms Entry.effect
#print axioms Entry.prepared_pc
#print axioms Entry.contents
#print axioms Entry.settings
#print axioms Entry.blob
#print axioms Entry.commitment
#print axioms Entry.proof
#print axioms Entry.scratch
#print axioms Entry.valid
#print axioms Entry.capacity
#print axioms Entry.first_pc

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
