import Proofs.KzgVerifyCellKzgProofBatch.ARMClearTrace

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {s t : State} {q : Address} {n : Nat}

def supply (c : Context) : Nat → State → Prop
  | 0, _ => True
  | n+1,s => s.mem.canWrite (ptr s) 8 = true ∧ supply c n (tick s)

structure Cursor (c : Context) (q : Address) (n : Nat) (s : State) : Prop where
  pc : s.pc = c.base + (if n = 0 then 864#64 else 852#64)
  image : Installed c s
  live : s.status = .Running
  dst : ptr s = q
  count : (left s).toNat = 8*n

attribute [local irreducible] tick

theorem Cursor.path (h : Cursor c q (n+1) s) (g : supply c (n+1) s) :
    Path c s (decodedEvents (code .iter) s) (tick s) := by
  rw [supply] at g
  have live := (effect s g.1).1.2.2.2.2.2.2.2.2.2.trans h.live
  unfold tick at live ⊢
  exact replay .iter _ (by simpa [offset] using h.pc) h.image live

theorem Cursor.next (h : Cursor c q (n+1) s) (g : supply c (n+1) s) :
    Cursor c (q + 8#64) n (tick s) ∧ supply c n (tick s) ∧
    Arrays.Keep s (tick s) ∧ Totals.Clear q 8 s.mem (tick s).mem := by
  have path := h.path g
  rw [supply] at g
  obtain ⟨keep,mem,pt,rem,loc⟩ := effect s g.1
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
  refine ⟨⟨?_,Blocks.keep path h.image,keep.2.2.2.2.2.2.2.2.2.trans h.live,pt,?_⟩,g.2,keep,?_⟩
  · rw [loc,h.pc,if_neg (Nat.succ_ne_zero n),if_congr test rfl rfl]
    split <;> simp [BitVec.add_assoc]
  · rw [rem,count]
  · rw [mem]
    exact Totals.Clear.word _ _

#print axioms Cursor.path
#print axioms Cursor.next
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
