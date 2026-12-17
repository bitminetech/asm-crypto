import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVEntryData
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Region)
open Crypto.Kzg.FrInverse.RISCV64 (entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_reg enteredFrame_sp)

structure BeforeWrite (s u : CPU) : Prop where
  stack : u.reg 2#5 = s.reg 2#5 - 112#64
  spillKept : Same (saved s).mem u.mem (spill s)
  outside : ∀ r, (Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.stack s).Disjoint r → Same s.mem u.mem r
  gp : u.reg 3#5 = s.reg 3#5
  tp : u.reg 4#5 = s.reg 4#5

variable {s u w : CPU} {b : Buffers} {q : Request} {fixed : Region → Prop}

theorem BeforeWrite.move (h : BeforeWrite s u) (k : Unchanged u w) : BeforeWrite s w := by
  refine ⟨k.stack.trans h.stack,?_,?_,k.gp.trans h.gp,k.tp.trans h.tp⟩
  · rw [k.memory]
    exact h.spillKept
  · rw [k.memory]
    exact h.outside

theorem BeforeWrite.finish (h : BeforeWrite s u) (a : EntryData s b q fixed) :
    FinishReady s u :=
  restore_saved a.spill_valid h.spillKept h.stack a.link

theorem EntryData.opened (a : EntryData s b q fixed)
    (c : Captured (saved s) (run capture (saved s)))
    (k : GuardKept (run capture (saved s)) (afterGuard s)) :
    BeforeWrite s (afterGuard s) := by
  have sp : (saved s).reg 2#5 = s.reg 2#5 - 112#64 := by
    rw [saved,(entered_frame_matches s).1]
    exact enteredFrame_sp .key s
  have fixedReg (r : Reg) (other : r ≠ 2#5) : (saved s).reg r = s.reg r := by
    rw [saved,(entered_frame_matches s).1,enteredFrame_reg _ _ _ other]
  refine ⟨k.stack.trans (c.stack.trans sp),?_,?_,
    k.gp.trans (c.gp.trans (fixedReg _ (by decide))),k.tp.trans (c.tp.trans (fixedReg _ (by decide)))⟩
  · rw [k.memory,c.memory]
    exact fun _ _ => rfl
  · intro r away
    rw [k.memory,c.memory]
    exact saved_away a.spill_valid (a.spill_apart away)

#print axioms EntryData.opened
#print axioms BeforeWrite.finish
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
