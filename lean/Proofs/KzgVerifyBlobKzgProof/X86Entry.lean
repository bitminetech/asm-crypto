import Proofs.KzgVerifyBlobKzgProof.Header
import Proofs.KzgVerifyBlobKzgProof.X86GateReplay
import Proofs.KzgVerifyBlobKzgProof.X86Saved

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

def linkSlot (a : Cpu) : Region := ⟨a.regs.get .rsp,8⟩

structure Link (l : Layout) (v : Input) (a : Cpu) : Prop where
  valid : (linkSlot a).Valid
  out : l.out.Disjoint (linkSlot a)
  scratch : (l.scratch v).Disjoint (linkSlot a)
  stackAway : (stack a).full.Disjoint (linkSlot a)
  target : canonical (a.mem.readSize .q (a.regs.get .rsp)) = true

structure Entry (l : Layout) (v : Input)
    (base : Val) (fast : Bool) (auth : Authority) (a : Cpu) : Prop where
  inputs : Space l v (stack a)
  stackAligned : (stack a).sp.toNat % 8 = 0
  data : Contents l v (memory a)
  headerRead : ∀ p, DataByte (rd l.work) p → canonical p = true ∧ auth.readable p
  regs : EntryRegs l base a
  link : Link l v a
  save : ∀ i < 6, ∀ p, DataByte ⟨true, a.regs.get .rsp - BitVec.ofNat 64 (8 * (i+1)),8⟩ p →
    canonical p = true ∧ auth.writable p
  restore : ∀ i ≤ 6, ∀ p, DataByte ⟨false, (stack a).body + 8#64 + BitVec.ofNat 64 (8 * i),8⟩ p →
    canonical p = true ∧ auth.readable p
  push : ∀ p, DataByte ⟨true,(stack a).child,8⟩ p → canonical p = true ∧ auth.writable p
  failed : canonical (base+240#64) = true
  code : CodeAuthority (instructions fast) base auth
  image : ∀ s, Effect l v (stack a) (memory a) (memory s) → loaded (instructions fast) base s

theorem Entry.capture (p : Entry l v base fast auth a) : Captured a (start a) :=
  capture_effect a p.regs.live

theorem Entry.effect (p : Entry l v base fast auth a) : Trail l v (stack a) (memory a) (memory (start a)) :=
  saved_frame p.inputs p.capture

open Wrapper (moved)

def prepared (a : Cpu) := moved (start a)
def testedA (a : Cpu) := firstTest (prepared a)

variable (p : Entry l v base fast auth a)
include p
attribute [local irreducible] start

theorem Entry.prepared_pc : (prepared a).rip = base + 32#64 := by
  change (start a).rip + 18#64 = _
  rw [p.capture.pc,p.regs.pc,BitVec.add_assoc]
  rfl

theorem Entry.contents : Data l v (memory (prepared a)) :=
  p.effect.data p.inputs p.data.data

theorem Entry.settings : (prepared a).regs.get .rbx = l.settings := by
  exact p.capture.settings.trans p.regs.settings

theorem Entry.blob : (prepared a).regs.get .rbp = l.blob := by
  exact p.capture.blob.trans p.regs.blob

theorem Entry.commitment : (prepared a).regs.get .r12 = l.commitment := by
  exact p.capture.commitment.trans p.regs.commitment

theorem Entry.proof : (prepared a).regs.get .r13 = l.proof := by
  exact p.capture.proof.trans p.regs.proof

theorem Entry.scratch : (prepared a).regs.get .r14 = l.work := by
  exact p.capture.scratch.trans p.regs.scratch

theorem Entry.valid : (prepared a).regs.get .r15 = l.valid := by
  exact p.capture.valid.trans p.regs.valid

theorem Entry.capacity : (firstCount (prepared a)).toNat = v.capacity := by
  unfold firstCount Crypto.Kzg.VerifyBlobKzgProof.X86_64.capacity
  rw [p.scratch,Crypto.X86_64.byteView_read64]
  exact p.effect.capacity p.inputs p.data

theorem Entry.first_pc : (testedA a).rip = base +
    (if required ≤ v.capacity then 58#64 else 240#64) := by
  have h := p.capacity
  unfold firstCount at h
  simp only [testedA,firstTest,h,p.prepared_pc,required,BitVec.add_assoc,← Nat.not_le,ite_not]
  split <;> rfl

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

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
