import Proofs.BlsPairingCheck.X86CopyBody

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

open Crypto.BlsFp12Conjugate (copyWords)
variable {j : Nat}
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)

open Crypto.ARM64.Imported (caller_region_read caller_region_write)

theorem Cursor.start_copy (h : Cursor start auth l 870 i n k s) :
    let t := execute readyCopy s
    Motion start auth l s (startEvents s) t ∧ Cursor start auth l (copyAt 0) i n k t ∧
      memory t = memory s ∧ Index l 0 t := by
  have eff := setup_copy h.ptrs h.active.live
  have grants : Crypto.BlsFp12CyclotomicPow.X86_64.Grants auth readyCopy s := ⟨⟨[],rfl,by simp⟩,trivial⟩
  have run : Path start auth s (startEvents s) (execute readyCopy s) :=
    .wrapper (scalar_observations copy_checked.1 h.pc grants (eff.1.live.trans h.active.live) h.active.placed)
  have imp : Impact l (stack start) (memory s) (memory (execute readyCopy s)) := by
    rw [eff.2.2.1]
    exact .refl _ _ _
  have step : Motion start auth l s (startEvents s) (execute readyCopy s) :=
    ⟨run,h.active.advance run eff.1 imp.keeps,eff.1,imp⟩
  refine ⟨step,h.advance step ?_ eff.2.2.2.1,eff.2.2.1,eff.2.2.2.2⟩
  rw [eff.2.1,h.pc,BitVec.add_assoc]
  rfl

theorem Cursor.copy_rights (h : Cursor start auth l 872 i n k s) (idx : Index l j s) (hj : j < 72) :
    Crypto.BlsFp12CyclotomicPow.X86_64.Grants auth wordCode s := by
  have p := h.active.access
  have r := p.frame.copy_src hj
  have w := p.frame.copy_dst hj
  have rd := fun q hit => p.reads q (.inr (.inr (.inl (r.inside q hit))))
  have wr := fun q hit => p.writes q (.inr (.inl (w.inside q hit)))
  apply word_grants _ _ h.active.live
  · intro m hm
    rw [idx.idx,h.ptrs.work,BitVec.add_assoc l.work _ 576#64,BitVec.add_comm _ 576#64,← BitVec.add_assoc]
    exact rd _ (caller_region_contains_offset _ r.valid m hm)
  · intro m hm
    rw [idx.idx,h.ptrs.work]
    exact wr _ (caller_region_contains_offset _ w.valid m hm)

theorem Active.copy_target (h : Active start auth l s) :
    canonical (start.rip + 872#64) = true := by
  have fit : 872 < byteLength (bytes hasADX) := by
    cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel
  exact ((h.placed.execute .wrapper).code 872 fit).1

#print axioms Cursor.start_copy
#print axioms Cursor.copy_rights
#print axioms Active.copy_target

end Crypto.BlsPairingCheck.X86_64
