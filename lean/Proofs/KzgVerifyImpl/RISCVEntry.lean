import Proofs.KzgVerifyImpl.RISCVLaunch
import Proofs.KzgVerifyImpl.RISCVSaved
import Proofs.KzgVerifyImpl.RISCVRelease
import Proofs.KzgVerifyImpl.Initial
import Proofs.BlsHashToG2Point.RISCVInitial

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : CPU}

structure Entry (l : Layout) (arg : Input)
    (base : Addr) (a : CPU) : Prop where
  space : Space l (stack a)
  data : Operands l (memory a) arg
  regs : EntryRegs l base a
  aligned : a.reg 1 &&& ~~~(1#64) = a.reg 1
  save : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack a 0 + savedOffset 0 slot) .double).permitted a.mem = true
  restore : ∀ slot ∈ frameSlots,
    (Access.read ((stack a).body + savedOffset 0 slot) .double).permitted a.mem = true
  header : (Access.write l.pairs .double).permitted a.mem = true
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → CodeLoadedAt base s
  code : ∀ s, Effect l (stack a) (memory a) (memory s) → CodeGrants riscvInstructions base s

theorem Entry.capture (_p : Entry l arg base a) : Captured a (start a) :=
  capture_effect a

theorem Entry.effect (p : Entry l arg base a) : Effect l (stack a) (memory a) (memory (start a)) :=
  saved_frame p.space p.capture

open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_canRead writeWords_perm)

open Crypto.HMACSHA256.RISCV64 (frameSlot)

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
  exact Nat.le_trans (by decide : 8*13 ≤ 112) distance



def offset : Phase → Nat
  | .start => 38
  | .negY => 50
  | .canonY => 62
  | .genP => 132
  | .mulP => 148
  | .addP => 162
  | .genH => 250
  | .negH => 262
  | .copy => 290
  | .negZ => 302
  | .canonZ => 314
  | .genQ => 402
  | .mulQ => 418
  | .addQ => 432
  | .count => 438

structure Progress (l : Layout) (base : Addr) (a s : CPU) (off : Nat) : Prop where
  regs : Active l (stack a) s
  pc : s.pc = base + BitVec.ofNat 64 off
  trail : Trail l (stack a) (memory (start a)) (memory s)

theorem Progress.effect {off : Nat} (h : Progress l base a s off) (p : Entry l arg base a) :
    Effect l (stack a) (memory a) (memory s) :=
  p.effect.trans h.trail.toEffect

structure At (l : Layout) (arg : Input) (base : Addr) (a s : CPU) (i : Phase) : Prop where
  path : Progress l base a s (offset i)
  data : Data l (memory s) arg i
  pool : i = .genH → s.reg 5#5 = base + BitVec.ofInt 64 riscvTwistDelta

theorem Entry.beginning (p : Entry l arg base a) : At l arg base a (start a) .start := by
  obtain ⟨active,pos⟩ := p.regs.enter p.capture
  exact ⟨⟨active,pos,.refl _ _ _⟩,p.initial,by intro h; cases h⟩

def AtExit (l : Layout) (arg : Input) (base : Addr) (a s : CPU) : Prop :=
  Progress l base a s 450 ∧ Result l (memory s) arg

#print axioms Entry.capture
#print axioms Entry.effect
#print axioms Entry.initial
#print axioms Progress.effect
#print axioms Entry.beginning

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
