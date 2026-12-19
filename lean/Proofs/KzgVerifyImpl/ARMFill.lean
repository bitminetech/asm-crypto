import Proofs.KzgVerifyImpl.ARMPublish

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


open Crypto.HMACSHA256.ARM64 (writeWords)

structure PadRights (l : Layout) (a : State) : Prop where
  write : ∀ second, ∀ i : Fin 6,
    a.mem.canWrite (l.pairs + padOffset second + BitVec.ofNat 64 (8 * i.val)) 8 = true

def padded (second : Bool) (s : State) := runDecoded (padCode second) s
def afterPad (second : Bool) : Nat := if second then 632 else 356

structure Filled (l : Layout) (base : Address) (a s t : State) (second : Bool) : Prop where
  regs : Active l (stack a) t
  pc : t.pc = base + BitVec.ofNat 64 (afterPad second)
  mem : memory t = writeWords (memory s) (l.pairs + padOffset second) (fun _ => 0) 6

theorem PadRights.current (p : Entry l arg base a) (g : PadRights l a) (second : Bool)
    (h : Progress l base a s (padPC second)) :
    ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x22 + padOffset second + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [h.regs.pairs]
  exact fun i => (retained_write_all (h.effect p).access _ _).trans (g.write second i)

theorem Progress.fill (p : Entry l arg base a) (g : PadRights l a) {second : Bool} (h : Progress l base a s (padPC second)) :
    Filled l base a s (padded second s) second := by
  obtain ⟨m,live,pc,stack,keep⟩ := pad_effect second s (g.current p second h)
  refine ⟨?_,?_,?_⟩
  · refine ⟨stack.trans h.regs.stack,
      (keep.regs 19 (by decide)).trans h.regs.setup,
      (keep.regs 20 (by decide)).trans h.regs.area,
      (keep.regs 21 (by decide)).trans h.regs.output,
      (keep.regs 22 (by decide)).trans h.regs.pairs,
      live.trans h.regs.live⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]
    cases second <;> rfl
  · rw [h.regs.pairs] at m
    exact m

theorem fill_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (g : PadRights l a) (k : PadRights l b) (second : Bool)
    (h : Progress l base a s (padPC second)) (j : Progress l base b t (padPC second))
    (same : a.sp = b.sp) :
    ∃ e, List.length e ≤ 4 ∧ LinkedExecution (imageAt base) s e (padded second s) ∧ LinkedExecution (imageAt base) t e (padded second t) := by
  have i := h.effect p
  have w := j.effect q
  have left := pad_linked second s h.pc h.regs.live (p.image _ i) (g.current p second h)
  have right := pad_linked second t j.pc j.regs.live (q.image _ w) (k.current q second j)
  have eq : s.sp = t.sp := by rw [h.regs.stack,j.regs.stack];simp only [stack,Stack.body,same]
  rw [eq,h.pc.trans j.pc.symm,h.regs.pairs.trans j.regs.pairs.symm] at left
  exact ⟨_,Nat.le_refl _,left,right⟩

#print axioms PadRights.current
#print axioms Progress.fill
#print axioms fill_pair

end Crypto.Kzg.VerifyImpl.ARM64.Stages
