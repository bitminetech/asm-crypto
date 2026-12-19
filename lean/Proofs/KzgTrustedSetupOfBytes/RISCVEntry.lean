import Proofs.KzgTrustedSetupOfBytes.RISCVMoves
import Proofs.KzgTrustedSetupOfBytes.RISCVSaved
import Proofs.BlsHashToG2Point.RISCVInitial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout v} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : CPU}

structure Entry {v : Input} (l : Layout v)
    (base : Addr) (a : CPU) : Prop where
  inputs : Space l (stack a)
  stackAligned : (stack a).sp.toNat % 8 = 0
  data : Contents l (memory a)
  lagrangeRead : (Access.read (l.lagrange.area.base + 16#64) .double).permitted a.mem = true
  monomialRead : (Access.read (l.monomial.area.base + 16#64) .double).permitted a.mem = true
  secondRead : (Access.read (l.second.area.base + 16#64) .double).permitted a.mem = true
  regs : EntryRegs l base a
  aligned : a.reg 1 &&& ~~~(1#64) = a.reg 1
  save : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack a 0 + savedOffset 0 slot) .double).permitted a.mem = true
  restore : ∀ slot ∈ frameSlots,
    (Access.read ((stack a).body + savedOffset 0 slot) .double).permitted a.mem = true
  image : ∀ s, Effect l.out (stack a) (memory a) (memory s) → CodeLoadedAt base s
  code : ∀ s, Effect l.out (stack a) (memory a) (memory s) → CodeGrants riscvInstructions base s

theorem Entry.capture (_p : Entry l base a) : Captured a (start a) :=
  capture_effect a

theorem Entry.effect (p : Entry l base a) : Frame (stack a) (memory a) (memory (start a)) :=
  saved_frame p.inputs.room p.capture

open Wrapper (moved)

def prepared (a : CPU) := moved (start a)
def testedA (a : CPU) := firstTest (prepared a)
def testedB (a : CPU) := middleTest (testedA a)
def testedC (a : CPU) := lastTest (testedB a)

variable (p : Entry l base a)
include p
attribute [local irreducible] start

theorem Entry.prepared_pc : (prepared a).pc = base + 36#64 := by
  change (start a).pc + 8#64 = _
  rw [p.capture.pc,p.regs.pc,BitVec.add_assoc]
  rfl

theorem Entry.contents : Contents l (memory (prepared a)) :=
  (p.effect.effect l.out).inputs p.inputs p.data

theorem Entry.lagrange : (prepared a).reg 9 = l.lagrange.area.base := by
  have h := p.capture.key.trans p.regs.lagrange
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using h

theorem Entry.monomial : (prepared a).reg 18 = l.monomial.area.base := by
  have h := p.capture.msg.trans p.regs.monomial
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using h

theorem Entry.second : (prepared a).reg 19 = l.second.area.base := by
  have h := p.capture.signature.trans p.regs.second
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using h

theorem Entry.output : (prepared a).reg 20 = l.out := by
  have h := p.capture.work.trans p.regs.output
  simpa (config := {decide := true}) [prepared,moved,CPU.reg,CPU.put] using h

theorem Entry.first_iff : firstCount (prepared a) = 196608#64 ↔ v.lagrange.size = 196608 := by
  change (prepared a).mem.read64 ((prepared a).reg 9+16#64) = 196608#64 ↔ _
  rw [p.lagrange,← BitVec.toNat_inj]
  change ((memory (prepared a)).read64 _).toNat = 196608 ↔ _
  rw [Source.count p.contents.lagrange]

theorem Entry.first_pc (atTest : (prepared a).pc = base + 36#64) :
    (testedA a).pc = base + (if v.lagrange.size = 196608 then 48#64 else 270#64) := by
  simp only [testedA,firstTest,p.first_iff,atTest,BitVec.add_assoc]
  split <;> rfl

theorem Entry.middle_iff : middleCount (testedA a) = (testedA a).reg 6 ↔ v.monomial.size = 196608 := by
  have eq : middleCount (testedA a) = (prepared a).mem.read64 ((prepared a).reg 18+16#64) := by
    simp (config := {decide := true}) [middleCount,testedA,firstTest,CPU.reg,CPU.put]
  rw [eq]
  have imm : (testedA a).reg 6 = 196608#64 := by
    simp (config := {decide := true}) [testedA,firstTest,CPU.reg,CPU.put]
  rw [imm]
  change (prepared a).mem.read64 ((prepared a).reg 18+16#64) = 196608#64 ↔ _
  rw [p.monomial,← BitVec.toNat_inj]
  change ((memory (prepared a)).read64 _).toNat = 196608 ↔ _
  rw [Source.count p.contents.monomial]

theorem Entry.middle_pc (atTest : (testedA a).pc = base + 48#64) :
    (testedB a).pc = base + (if v.monomial.size = 196608 then 56#64 else 270#64) := by
  simp only [testedB,middleTest,p.middle_iff,atTest,BitVec.add_assoc]
  split <;> rfl

theorem Entry.last_iff : lastCount (testedB a) = 6240#64 ↔ v.second.size = 6240 := by
  have eq : lastCount (testedB a) = (prepared a).mem.read64 ((prepared a).reg 19+16#64) := by
    simp (config := {decide := true}) [lastCount,testedB,middleTest,testedA,firstTest,CPU.reg,CPU.put]
  rw [eq]
  change (prepared a).mem.read64 ((prepared a).reg 19+16#64) = 6240#64 ↔ _
  rw [p.second,← BitVec.toNat_inj]
  change ((memory (prepared a)).read64 _).toNat = 6240 ↔ _
  rw [Source.count p.contents.second]

theorem Entry.last_pc (atTest : (testedB a).pc = base + 56#64) :
    (testedC a).pc = base + (if v.second.size = 6240 then 70#64 else 270#64) := by
  simp only [testedC,lastTest,p.last_iff,atTest,BitVec.add_assoc]
  split <;> rfl

#print axioms Entry.capture
#print axioms Entry.effect
#print axioms Entry.prepared_pc
#print axioms Entry.contents
#print axioms Entry.lagrange
#print axioms Entry.monomial
#print axioms Entry.second
#print axioms Entry.output
#print axioms Entry.first_iff
#print axioms Entry.first_pc
#print axioms Entry.middle_iff
#print axioms Entry.middle_pc
#print axioms Entry.last_iff
#print axioms Entry.last_pc

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
