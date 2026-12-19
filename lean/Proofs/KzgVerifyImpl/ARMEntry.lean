import Proofs.KzgVerifyImpl.ARMLaunch
import Proofs.KzgVerifyImpl.ARMSaved
import Proofs.KzgVerifyImpl.ARMRelease
import Proofs.KzgVerifyImpl.Initial
import Proofs.BlsHashToG2Point.ARMInitial

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : State}

structure Entry (l : Layout) (arg : Input)
    (base : Address) (a : State) : Prop where
  space : Space l (stack a)
  data : Operands l (memory a) arg
  regs : EntryRegs l base a
  aligned : a.spAligned = true
  frame : (a.sp - 96#64) &&& 15#64 = 0#64
  save : ∀ i : Fin 12, a.mem.canWrite (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  read : ∀ i : Fin 12, a.mem.canRead (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  header : a.mem.canWrite l.pairs 8 = true
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → (imageAt base .wrapper).CodeLoaded s.mem

theorem Entry.capture (p : Entry l arg base a) : CaptureFacts a (start a) :=
  capture_effect a p.aligned p.frame p.save

theorem Entry.effect (p : Entry l arg base a) : Effect l (stack a) (memory a) (memory (start a)) :=
  saved_frame p.space p.capture

open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_canRead writeWords_perm)
open Crypto.HMACSHA256.ARM64 (frameMem)

theorem Entry.initial (p : Entry l arg base a) : AfterStart l (memory (start a)) arg := by
  apply p.data.spill p.space
  have room := p.space
  have h := p.capture
  unfold memory
  intro p outside
  have away := fun hit => outside (spill_full room p hit)
  have distance := caller_outside_delta _ (spill_valid room) p away
  rw [h.memory]
  apply writeWords_outside
  exact distance



def offset : Phase → Nat
  | .start => 44
  | .negY => 56
  | .canonY => 68
  | .genP => 164
  | .mulP => 180
  | .addP => 196
  | .genH => 356
  | .negH => 368
  | .copy => 448
  | .negZ => 460
  | .canonZ => 472
  | .genQ => 632
  | .mulQ => 648
  | .addQ => 664
  | .count => 672

structure Progress (l : Layout) (base : Address) (a s : State) (off : Nat) : Prop where
  regs : Active l (stack a) s
  pc : s.pc = base + BitVec.ofNat 64 off
  trail : Trail l (stack a) (memory (start a)) (memory s)

theorem Progress.effect {off : Nat} (h : Progress l base a s off) (p : Entry l arg base a) :
    Effect l (stack a) (memory a) (memory s) :=
  p.effect.trans h.trail.toEffect

structure At (l : Layout) (arg : Input) (base : Address) (a s : State) (i : Phase) : Prop where
  path : Progress l base a s (offset i)
  data : Data l (memory s) arg i

theorem Entry.beginning (p : Entry l arg base a) : At l arg base a (start a) .start := by
  obtain ⟨active,pos⟩ := p.regs.enter p.capture
  exact ⟨⟨active,pos,.refl _ _ _⟩,p.initial⟩

def AtExit (l : Layout) (arg : Input) (base : Address) (a s : State) : Prop :=
  Progress l base a s 688 ∧ Result l (memory s) arg

#print axioms Entry.capture
#print axioms Entry.effect
#print axioms Entry.initial
#print axioms Progress.effect
#print axioms Entry.beginning

end Crypto.Kzg.VerifyImpl.ARM64.Stages
