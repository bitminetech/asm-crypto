import Proofs.KzgTrustedSetupOfBytes.RISCVEntry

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

open Wrapper (moveLog)
attribute [local irreducible] start prepared


theorem Entry.at_moves (p : Entry l base a) : (start a).pc = base + 28#64 := by
  rw [p.capture.pc,p.regs.pc]

theorem Entry.moves (p : Entry l base a) :
    Replay base (start a) (moveLog (start a)) (prepared a) := by
  unfold prepared
  exact Wrapper.moves_linked _ p.at_moves (p.image _ (p.effect.effect l.out))
    (p.code _ (p.effect.effect l.out))

theorem Entry.begin_pair (p : Entry l base a) (q : Entry l base b) (sp : a.reg 2#5 = b.reg 2#5) :
    ∃ e : List (List Access), e.length = 18 ∧ Replay base a e (prepared a) ∧
      Replay base b e (prepared b) := by
  have eq : moveLog (start a) = moveLog (start b) := by
    rw [moveLog,moveLog,p.at_moves,q.at_moves]

  obtain ⟨e,len,left,right⟩ := Wrapper.capture_paired a b p.regs.pc q.regs.pc sp
    (p.image _ ⟨.refl _,fun _ _ _ => rfl⟩) (q.image _ ⟨.refl _,fun _ _ _ => rfl⟩)
    (p.code _ ⟨.refl _,fun _ _ _ => rfl⟩) (q.code _ ⟨.refl _,fun _ _ _ => rfl⟩)
    p.save q.save
  have left : Replay base a e (start a) := by unfold start; exact left
  have right : Replay base b e (start b) := by unfold start; exact right
  exact ⟨e ++ moveLog (start a),by rw [List.length_append,len];rfl,left.append p.moves,
    right.append (by rw [eq]; exact q.moves)⟩

#print axioms Entry.at_moves
#print axioms Entry.moves
#print axioms Entry.begin_pair

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
