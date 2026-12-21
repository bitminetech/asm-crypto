import Proofs.KzgRecoverCellsAndKzgProofs.ARMZeroIter

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {site : Site} {c : Context} {s t : State} {q : Address} {n : Nat}

def supply (c : Context) : Nat → State → Prop
  | 0, _ => True
  | n+1,s => Write s ∧ supply c n (tick s)

structure Cursor (site : Site) (c : Context) (q : Address) (n : Nat) (s : State) : Prop where
  pc : s.pc = c.base + (if n = 0 then site.after else BitVec.ofNat 64 site.loop)
  image : Installed c s
  live : s.status = .Running
  dst : ptr s = q
  count : (left s).toNat = n
  fit : 16*n < 2^64

attribute [local irreducible] tick

theorem Cursor.path (h : Cursor site c q (n+1) s) (g : supply c (n+1) s) :
    Path c s (decodedEvents iteration s) (tick s) := by
  rw [supply] at g
  have live := (effect s g.1).1.2.2.2.2.2.2.2.2.2.trans h.live
  unfold tick at live ⊢
  exact replay site _ (by simpa using h.pc) h.image live

theorem Cursor.next (h : Cursor site c q (n+1) s) (g : supply c (n+1) s) :
    Cursor site c (q + 16#64) n (tick s) ∧ supply c n (tick s) ∧
    Transform.Keep s (tick s) ∧ ((tick s).readReg64 .x28 = s.readReg64 .x28 ∧ (tick s).readReg64 .x27 = s.readReg64 .x27) ∧
    Crypto.Kzg.VerifyCellKzgProofBatch.Totals.Clear q 16 s.mem (tick s).mem := by
  have path := h.path g
  rw [supply] at g
  obtain ⟨keep,reg,mem,pt,rem,loc⟩ := effect s g.1
  rw [h.dst] at mem pt
  have count : (left s - 1#64).toNat = n := by
    have := (left s).isLt
    have := h.count
    rw [BitVec.toNat_sub]
    simp only [show (1#64).toNat = 1 by decide]
    omega
  have test : left s - 1#64 = 0#64 ↔ n = 0 := by
    constructor
    · intro zero
      rw [zero] at count
      change 0 = n at count
      omega
    · intro zero
      apply BitVec.eq_of_toNat_eq
      rw [count,zero]
      rfl
  refine ⟨⟨?_,Blocks.keep path h.image,keep.2.2.2.2.2.2.2.2.2.trans h.live,pt,?_,by have := h.fit; omega⟩,g.2,keep,reg,?_⟩
  · rw [loc,h.pc,if_neg (Nat.succ_ne_zero n),if_congr test rfl rfl]
    split <;> simp [Site.after,BitVec.add_assoc]
  · rw [rem,count]
  · rw [mem]
    exact (Crypto.Kzg.VerifyCellKzgProofBatch.Totals.Clear.word q s.mem).extend (width := 8) (Crypto.Kzg.VerifyCellKzgProofBatch.Totals.Clear.word _ _) (by decide)

#print axioms Cursor.path
#print axioms Cursor.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Clear
