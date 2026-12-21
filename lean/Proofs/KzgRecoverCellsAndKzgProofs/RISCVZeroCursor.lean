import Proofs.KzgRecoverCellsAndKzgProofs.RISCVZeroIter

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift li add)

variable {site : Site} {c : Context} {s t : CPU} {q : Address} {n : Nat}

def supply (c : Context) : Nat → CPU → Prop
  | 0, _ => True
  | n+1,s => Grants c s ∧ supply c n (tick s)

structure Cursor (site : Site) (c : Context) (q : Address) (n : Nat) (s : CPU) : Prop where
  pc : s.pc = c.base + (if n = 0 then site.after else BitVec.ofNat 64 site.loop)
  image : Installed c s
  dst : ptr s = q
  count : (left s).toNat = 8*n

attribute [local irreducible] tick

theorem Cursor.path (h : Cursor site c q (n+1) s) (g : supply c (n+1) s) :
    Path c s (observations iteration s) (tick s) := by
  rw [supply] at g
  unfold tick
  exact replay site _ (by simpa using h.pc) h.image g.1

theorem Cursor.next (h : Cursor site c q (n+1) s) (g : supply c (n+1) s) :
    Cursor site c (q + 8#64) n (tick s) ∧ supply c n (tick s) ∧
    Transform.Keep s (tick s) ∧ ((tick s).reg 26 = s.reg 26 ∧ (tick s).reg 25 = s.reg 25) ∧ Crypto.Kzg.VerifyCellKzgProofBatch.Totals.Clear q 8 s.mem (tick s).mem := by
  have path := h.path g
  rw [supply] at g
  obtain ⟨keep,reg,mem,pt,rem,loc⟩ := effect s
  rw [h.dst] at mem pt
  have count : (left s - 8#64).toNat = 8*n := by
    have := (left s).isLt
    have := h.count
    rw [BitVec.toNat_sub]
    simp only [show (8#64).toNat = 8 by decide]
    omega
  have test : left s - 8#64 = 0#64 ↔ n = 0 := by
    constructor
    · intro zero
      rw [zero] at count
      change 0 = 8*n at count
      omega
    · intro zero
      apply BitVec.eq_of_toNat_eq
      rw [count,zero]
      rfl
  refine ⟨⟨?_,Blocks.keep path h.image,pt,?_⟩,g.2,keep,reg,?_⟩
  · rw [loc,h.pc,if_neg (Nat.succ_ne_zero n),if_congr test rfl rfl]
    split <;> simp [Site.after,BitVec.add_assoc]
  · rw [rem,count]
  · rw [mem]
    exact Crypto.Kzg.VerifyCellKzgProofBatch.Totals.Clear.word _ _

#print axioms Cursor.path
#print axioms Cursor.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear
