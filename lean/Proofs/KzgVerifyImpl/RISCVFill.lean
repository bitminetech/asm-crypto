import Proofs.KzgVerifyImpl.RISCVPublish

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


open Crypto.HMACSHA256.ARM64 (writeWords)

structure PadRights (l : Layout) (a : CPU) : Prop where
  write : ∀ second, ∀ i < 6,
    (Access.write (l.pairs + padOffset second + BitVec.ofNat 64 (8 * i)) .double).permitted a.mem = true

def padded (second : Bool) (s : CPU) := padOut second s
def afterPad (second : Bool) : Nat := if second then 402 else 250

structure Filled (l : Layout) (base : Addr) (a s t : CPU) (second : Bool) : Prop where
  regs : Active l (stack a) t
  pc : t.pc = base + BitVec.ofNat 64 (afterPad second)
  mem : memory t = writeWords (memory s) (l.pairs + padOffset second) (fun _ => 0) 6
  pool : t.reg 5#5 = s.reg 5#5

theorem PadRights.current (p : Entry l arg base a) (g : PadRights l a) (second : Bool)
    (h : Progress l base a s (padPC second)) :
    ∀ i < 6, (Access.write (s.reg 20#5 + padOffset second + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true := by
  rw [h.regs.pairs]
  exact fun i hi => retained_access (h.effect p).access _ (g.write second i hi)

theorem Progress.fill {second : Bool} (h : Progress l base a s (padPC second)) :
    Filled l base a s (padded second s) second := by
  obtain ⟨m,pc,keep⟩ := pad_effect second s
  refine ⟨?_,?_,?_,keep 5#5 (by unfold padKeep; decide +kernel)⟩
  · refine ⟨(keep 2#5 (by unfold padKeep; decide +kernel)).trans h.regs.stack,
      (keep 9#5 (by unfold padKeep; decide +kernel)).trans h.regs.setup,
      (keep 18#5 (by unfold padKeep; decide +kernel)).trans h.regs.area,
      (keep 19#5 (by unfold padKeep; decide +kernel)).trans h.regs.output,
      (keep 20#5 (by unfold padKeep; decide +kernel)).trans h.regs.pairs⟩
  · refine pc.trans ?_
    rw [h.pc,BitVec.add_assoc]
    cases second <;> rfl
  · rw [h.regs.pairs] at m
    exact m

theorem fill_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (g : PadRights l a) (k : PadRights l b) (second : Bool)
    (h : Progress l base a s (padPC second)) (j : Progress l base b t (padPC second))
    (_same : a.reg 2#5 = b.reg 2#5) :
    ∃ e, List.length e ≤ 26 ∧ Replay base s e (padded second s) ∧ Replay base t e (padded second t) := by
  have i := h.effect p
  have w := j.effect q
  have left := pad_linked second s h.pc (p.image _ i) (p.code _ i) (g.current p second h)
  have right := pad_linked second t j.pc (q.image _ w) (q.code _ w) (k.current q second j)
  obtain ⟨eq,len⟩ := pad_same second s t (h.pc.trans j.pc.symm) (h.regs.pairs.trans j.regs.pairs.symm)
  rw [← eq] at right
  exact ⟨_,Nat.le_of_eq len,left,right⟩

#print axioms PadRights.current
#print axioms Progress.fill
#print axioms fill_pair

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
