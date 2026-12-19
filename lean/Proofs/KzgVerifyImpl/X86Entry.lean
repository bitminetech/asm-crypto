import Proofs.KzgVerifyImpl.X86Launch
import Proofs.KzgVerifyImpl.X86Saved
import Proofs.KzgVerifyImpl.X86Release
import Proofs.KzgVerifyImpl.Initial

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : Cpu} {fast : Bool} {auth right : Authority}

def linkSlot (a : Cpu) : Region := ⟨a.regs.get .rsp,8⟩

structure Link (l : Layout) (a : Cpu) : Prop where
  valid : (linkSlot a).Valid
  work : l.state.Disjoint (linkSlot a)
  out : l.out.Disjoint (linkSlot a)
  stackAway : (stack a).full.Disjoint (linkSlot a)
  target : canonical (a.mem.readSize .q (a.regs.get .rsp)) = true

structure Entry (l : Layout) (arg : Input)
    (base : Val) (fast : Bool) (auth : Authority) (a : Cpu) : Prop where
  space : Space l (stack a)
  data : Operands l (memory a) arg
  regs : EntryRegs l base a
  link : Link l a
  save : ∀ i < 6, ∀ p, DataByte ⟨true, a.regs.get .rsp - BitVec.ofNat 64 (8 * (i+1)),8⟩ p →
    canonical p = true ∧ auth.writable p
  restore : ∀ i ≤ 6, ∀ p, DataByte ⟨false, (stack a).body + 8#64 + BitVec.ofNat 64 (8 * i),8⟩ p →
    canonical p = true ∧ auth.readable p
  push : ∀ p, DataByte ⟨true,(stack a).child,8⟩ p → canonical p = true ∧ auth.writable p
  header : ∀ p, DataByte ⟨true,l.pairs,8⟩ p → canonical p = true ∧ auth.writable p
  targets : ∀ site : CallSite, canonical (site.target fast base) = true
  code : CodeAuthority (bytes fast) base auth
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → loaded (bytes fast) base s

theorem Entry.capture (p : Entry l arg base fast auth a) : Captured a (start a) :=
  capture_effect a p.regs.live

theorem Entry.effect (p : Entry l arg base fast auth a) : Effect l (stack a) (memory a) (memory (start a)) :=
  saved_frame p.space p.capture

open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_canRead writeWords_perm)

open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_outside pushedMemory)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)

theorem Entry.initial (p : Entry l arg base fast auth a) : AfterStart l (memory (start a)) arg := by
  apply p.data.spill p.space
  have room := p.space
  have h := p.capture
  unfold memory
  intro p outside
  have away := fun hit => outside (spill_full room p hit)
  have bound := caller_outside_delta _ (spill_valid room) p away
  have cell := frame_saved_outside .entry a p bound
  rw [frame_saved_memory] at cell
  change some (none,(start a).mem.read p) = some (none,a.mem.read p)
  rw [h.memory,cell]



def offset : Phase → Nat
  | .start => 30
  | .negY => 49
  | .canonY => 68
  | .genP => 307
  | .mulP => 330
  | .addP => 350
  | .genH => 814
  | .negH => 833
  | .copy => 1099
  | .negZ => 1118
  | .canonZ => 1137
  | .genQ => 1601
  | .mulQ => 1627
  | .addQ => 1649
  | .count => 1657

structure Progress (l : Layout) (base : Val) (a s : Cpu) (off : Nat) : Prop where
  regs : Active l (stack a) s
  pc : s.rip = base + BitVec.ofNat 64 off
  trail : Trail l (stack a) (memory (start a)) (memory s)

theorem Progress.effect {off : Nat} (h : Progress l base a s off) (p : Entry l arg base fast auth a) :
    Effect l (stack a) (memory a) (memory s) :=
  p.effect.trans h.trail.toEffect

structure At (l : Layout) (arg : Input) (base : Val) (a s : Cpu) (i : Phase) : Prop where
  path : Progress l base a s (offset i)
  data : Data l (memory s) arg i

theorem Entry.beginning (p : Entry l arg base fast auth a) : At l arg base a (start a) .start := by
  obtain ⟨active,pos⟩ := p.regs.enter p.capture
  exact ⟨⟨active,pos,.refl _ _ _⟩,p.initial⟩

def AtExit (l : Layout) (arg : Input) (base : Val) (a s : Cpu) : Prop :=
  Progress l base a s 1675 ∧ Result l (memory s) arg

#print axioms Entry.capture
#print axioms Entry.effect
#print axioms Entry.initial
#print axioms Progress.effect
#print axioms Entry.beginning

end Crypto.Kzg.VerifyImpl.X86_64.Stages
