import Proofs.KzgVerifyCellKzgProofBatch.RISCVResetOps

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Reset
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift li add)

variable {c : Context} {s t : CPU} {q : Address} {n : Nat}

open Clear (tick ptr left effect)

def supply (c : Context) : Nat → CPU → Prop
  | 0, _ => True
  | n+1,s => Grants c .iter s ∧ supply c n (tick s)

structure Cursor (c : Context) (q : Address) (n : Nat) (s : CPU) : Prop where
  pc : s.pc = c.base + (if n = 0 then 876#64 else 866#64)
  image : Installed c s
  dst : ptr s = q
  count : (left s).toNat = 8*n

theorem sum_kept (s : CPU) : (tick s).reg 26 = s.reg 26 := by
  by_cases endAt : s.regs[15] + 18446744073709551608#64 = 0#64
  all_goals simp (config := {decide := true}) [tick,Clear.code,execute,add,ins,lift,Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step,CPU.reg,CPU.put,CPU.write,CPU.advance,Branch.taken,endAt]

#print axioms sum_kept

attribute [local irreducible] tick

theorem Cursor.path (h : Cursor c q (n+1) s) (g : supply c (n+1) s) :
    Path c s (observations (code .iter) s) (tick s) := by
  rw [supply] at g
  unfold tick
  exact replay .iter _ (by simpa [offset] using h.pc) h.image g.1

theorem Cursor.next (h : Cursor c q (n+1) s) (g : supply c (n+1) s) :
    Cursor c (q + 8#64) n (tick s) ∧ supply c n (tick s) ∧
    Arrays.Keep s (tick s) ∧ (tick s).reg 26 = s.reg 26 ∧ Totals.Clear q 8 s.mem (tick s).mem := by
  have path := h.path g
  rw [supply] at g
  obtain ⟨keep,mem,pt,rem,loc⟩ := effect s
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
  refine ⟨⟨?_,Blocks.keep path h.image,pt,?_⟩,g.2,keep,?_,?_⟩
  · rw [loc,h.pc,if_neg (Nat.succ_ne_zero n),if_congr test rfl rfl]
    split <;> simp [BitVec.add_assoc]
  · rw [rem,count]
  · exact sum_kept s
  · rw [mem]
    exact Totals.Clear.word _ _

#print axioms Cursor.path
#print axioms Cursor.next
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Reset
