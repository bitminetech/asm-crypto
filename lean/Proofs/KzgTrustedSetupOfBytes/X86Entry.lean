import Proofs.KzgTrustedSetupOfBytes.X86Moves
import Proofs.KzgTrustedSetupOfBytes.X86Saved

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout v} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

def linkSlot (a : Cpu) : Region := ⟨a.regs.get .rsp,8⟩

structure Link {v : Input} (l : Layout v) (a : Cpu) : Prop where
  valid : (linkSlot a).Valid
  out : (settings l.out).Disjoint (linkSlot a)
  stackAway : (stack a).full.Disjoint (linkSlot a)
  target : canonical (a.mem.readSize .q (a.regs.get .rsp)) = true

structure Entry {v : Input} (l : Layout v)
    (base : Val) (fast : Bool) (auth : Authority) (a : Cpu) : Prop where
  inputs : Space l (stack a)
  stackAligned : (stack a).sp.toNat % 8 = 0
  data : Contents l (memory a)
  lagrangeRead : ∀ p, DataByte (rd (l.lagrange.area.base + 16#64)) p → canonical p = true ∧ auth.readable p
  monomialRead : ∀ p, DataByte (rd (l.monomial.area.base + 16#64)) p → canonical p = true ∧ auth.readable p
  secondRead : ∀ p, DataByte (rd (l.second.area.base + 16#64)) p → canonical p = true ∧ auth.readable p
  regs : EntryRegs l base a
  link : Link l a
  save : ∀ i < 6, ∀ p, DataByte ⟨true, a.regs.get .rsp - BitVec.ofNat 64 (8 * (i+1)),8⟩ p →
    canonical p = true ∧ auth.writable p
  restore : ∀ i ≤ 6, ∀ p, DataByte ⟨false, (stack a).body + 8#64 + BitVec.ofNat 64 (8 * i),8⟩ p →
    canonical p = true ∧ auth.readable p
  push : ∀ p, DataByte ⟨true,(stack a).child,8⟩ p → canonical p = true ∧ auth.writable p
  failed : canonical (base+281#64) = true
  code : CodeAuthority (instructions fast) base auth
  image : ∀ s, Effect l.out (stack a) (memory a) (memory s) → loaded (instructions fast) base s

theorem Entry.capture (p : Entry l base fast auth a) : Captured a (start a) :=
  capture_effect a p.regs.live

theorem Entry.effect (p : Entry l base fast auth a) : Frame (stack a) (memory a) (memory (start a)) :=
  saved_frame p.inputs.room p.capture

open Wrapper (moved)

def prepared (a : Cpu) := moved (start a)
def testedA (a : Cpu) := firstTest (prepared a)
def testedB (a : Cpu) := middleTest (testedA a)
def testedC (a : Cpu) := lastTest (testedB a)

variable (p : Entry l base fast auth a)
include p
attribute [local irreducible] start

theorem Entry.prepared_pc : (prepared a).rip = base + 26#64 := by
  change (start a).rip + 12#64 = _
  rw [p.capture.pc,p.regs.pc,BitVec.add_assoc]
  rfl

theorem Entry.contents : Contents l (memory (prepared a)) :=
  (p.effect.effect l.out).inputs p.inputs p.data

theorem Entry.lagrange : (prepared a).regs.get .rbx = l.lagrange.area.base := by
  have h := p.capture.key.trans p.regs.lagrange
  exact h

theorem Entry.monomial : (prepared a).regs.get .rbp = l.monomial.area.base := by
  have h := p.capture.msg.trans p.regs.monomial
  exact h

theorem Entry.second : (prepared a).regs.get .r12 = l.second.area.base := by
  have h := p.capture.signature.trans p.regs.second
  exact h

theorem Entry.output : (prepared a).regs.get .r13 = l.out := by
  have h := p.capture.work.trans p.regs.output
  exact h

theorem Entry.first_iff : firstCount (prepared a) = 196608#64 ↔ v.lagrange.size = 196608 := by
  change (prepared a).mem.readSize .q ((prepared a).regs.get .rbx+16#64) = 196608#64 ↔ _
  rw [p.lagrange,Crypto.X86_64.byteView_read64,← BitVec.toNat_inj]
  change ((memory (prepared a)).read64 _).toNat = 196608 ↔ _
  rw [Source.count p.contents.lagrange]

theorem Entry.first_pc (atTest : (prepared a).rip = base + 26#64) :
    (testedA a).rip = base + (if v.lagrange.size = 196608 then 40#64 else 281#64) := by
  simp only [testedA,firstTest,p.first_iff,atTest,BitVec.add_assoc]
  split <;> rfl

theorem Entry.middle_iff : middleCount (testedA a) = 196608#64 ↔ v.monomial.size = 196608 := by
  change (prepared a).mem.readSize .q ((prepared a).regs.get .rbp+16#64) = 196608#64 ↔ _
  rw [p.monomial,Crypto.X86_64.byteView_read64,← BitVec.toNat_inj]
  change ((memory (prepared a)).read64 _).toNat = 196608 ↔ _
  rw [Source.count p.contents.monomial]

theorem Entry.middle_pc (atTest : (testedA a).rip = base + 40#64) :
    (testedB a).rip = base + (if v.monomial.size = 196608 then 54#64 else 281#64) := by
  simp only [testedB,middleTest,p.middle_iff,atTest,BitVec.add_assoc]
  split <;> rfl

theorem Entry.last_iff : lastCount (testedB a) = 6240#64 ↔ v.second.size = 6240 := by
  change (prepared a).mem.readSize .q ((prepared a).regs.get .r12+16#64) = 6240#64 ↔ _
  rw [p.second,Crypto.X86_64.byteView_read64,← BitVec.toNat_inj]
  change ((memory (prepared a)).read64 _).toNat = 6240 ↔ _
  rw [Source.count p.contents.second]

theorem Entry.last_pc (atTest : (testedB a).rip = base + 54#64) :
    (testedC a).rip = base + (if v.second.size = 6240 then 69#64 else 281#64) := by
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

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
