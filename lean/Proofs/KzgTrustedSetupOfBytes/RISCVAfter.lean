import Proofs.KzgTrustedSetupOfBytes.RISCVSelect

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

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)
open Wrapper (tested bumped testLog bumpLog test_linked bump_linked)

structure Back (l : Layout v) (base : Addr) (a s : CPU) (c : Series) (i : Fin c.count) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (returnPC c)
  regs : Registers l a s
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  effect : Effect l.out (stack a) (memory a) (memory s)
  cursor : Cursor l s c i.val
  success : s.reg 10 = 0 → Prefix v l.out (memory s) (c.prior + (i.val+1))
  invalid : s.reg 10 ≠ 0 → ∀ q, ¬Decoded v q

structure Next (l : Layout v) (base : Addr) (a s : CPU) (c : Series) (i : Fin c.count) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (bumpPC c)
  progress : Progress l a s (c.prior + (i.val+1))
  cursor : Cursor l s c i.val

theorem AtCall.back (p : Entry l base a) (h : AtCall l base a s c i)
    (pc : t.pc = base + BitVec.ofNat 64 (returnPC c)) (r : Registers l a t)
    (u : Cursor l t c i.val) (eff : ItemEffect (c := c) l (stack a) i (memory s) (memory t))
    (ok : Parsed v l.out (memory t) (c.position i) (t.reg 10)) :
    Back l base a t c i :=
  ⟨pc,r,h.progress.saved.trans eff.saved,h.progress.effect.trans (eff.effect p.inputs.valid),u,
    fun z => (h.progress.update p r eff (ok.1 z)).points,ok.2⟩

theorem Back.test_pc (h : Back l base a s c i) :
    (tested c s).pc = base + (if s.reg 10 = 0 then BitVec.ofNat 64 (bumpPC c) else 270#64) := by
  simp only [tested,h.pc,BitVec.add_assoc]
  split <;> cases c <;> rfl

theorem Back.failed (h : Back l base a s c i) (bad : s.reg 10 ≠ 0) :
    Ready l base .invalid a (tested c s) := by
  have keep := test_preserves c s
  have r := h.regs.keep keep.toSteady
  refine ⟨?_,r.sp,?_,?_,r.fixed⟩
  · rw [h.test_pc,if_neg bad];rfl
  · unfold memory
    rw [keep.mem]
    exact h.saved
  · unfold memory
    rw [keep.mem]
    exact Answer.reject h.effect (h.invalid bad)

theorem Back.passed (h : Back l base a s c i) (ok : s.reg 10 = 0) :
    Next l base a (tested c s) c i := by
  have keep := test_preserves c s
  have r : Progress l a s (c.prior + (i.val+1)) := ⟨h.regs,h.saved,h.effect,h.success ok⟩
  exact ⟨by rw [h.test_pc,if_pos ok],r.keep keep.toSteady,h.cursor.keep keep⟩

theorem increment (i : Fin c.count) :
    (BitVec.ofNat 64 i.val + 1#64).toNat = i.val+1 := by
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt i.isLt c.length_bound.2)

theorem Next.advance (h : Next l base a s c i) : Loop l base a (bumped c s) c (i.val+1) := by
  have keep := bump_preserves c s
  refine ⟨?_,h.progress.keep keep,h.cursor.next keep ?_⟩
  · simp only [bumped,h.cursor.count,increment,h.pc,BitVec.add_assoc]
    split <;> cases c <;> rfl

  · have eq : (bumped c s).reg 22 = s.reg 22 + 1#64 := by
      simp (config := {decide := true}) [bumped,CPU.reg,CPU.put]
    rw [eq,h.cursor.count,BitVec.ofNat_add]

#print axioms AtCall.back
#print axioms Back.test_pc
#print axioms Back.failed
#print axioms Back.passed
#print axioms increment
#print axioms Next.advance

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
