import Proofs.KzgTrustedSetupOfBytes.ARMSelect

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout v} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : State}

variable {fast : Bool}
variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)
open Wrapper (tested bumped testLog bumpLog test_linked bump_linked)

structure Back (l : Layout v) (base : Address) (fast : Bool) (a s : State) (c : Series) (i : Fin c.count) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (returnPC c)
  regs : Registers l fast a s
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  effect : Effect l.out (stack a) (memory a) (memory s)
  cursor : Cursor l s c i.val
  success : s.readReg64 .x0 = 0 → Prefix v l.out (memory s) (c.prior + (i.val+1))
  invalid : s.readReg64 .x0 ≠ 0 → ∀ q, ¬Decoded v q

structure Next (l : Layout v) (base : Address) (fast : Bool) (a s : State) (c : Series) (i : Fin c.count) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (bumpPC c)
  progress : Progress l fast a s (c.prior + (i.val+1))
  cursor : Cursor l s c i.val

theorem AtCall.back (p : Entry l base a) (h : AtCall l base fast a s c i)
    (pc : t.pc = base + BitVec.ofNat 64 (returnPC c)) (r : Registers l fast a t)
    (u : Cursor l t c i.val) (eff : ItemEffect (c := c) l (stack a) i (memory s) (memory t))
    (ok : Parsed v l.out (memory t) (c.position i) (t.readReg64 .x0)) :
    Back l base fast a t c i :=
  ⟨pc,r,h.progress.saved.trans eff.saved,h.progress.effect.trans (eff.effect p.inputs.valid),u,
    fun z => (h.progress.update p r eff (ok.1 z)).points,ok.2⟩

theorem Back.test_pc (h : Back l base fast a s c i) :
    (tested c s).pc = base + (if s.readReg64 .x0 = 0 then BitVec.ofNat 64 (bumpPC c) else 280#64) := by
  simp only [tested,h.pc,BitVec.add_assoc]
  split <;> cases c <;> rfl

theorem Back.failed (h : Back l base fast a s c i) (bad : s.readReg64 .x0 ≠ 0) :
    Ready l base fast .invalid a (tested c s) := by
  have keep := test_preserves c s
  have r := h.regs.keep keep.toSteady
  refine ⟨?_,r.sp,?_,?_,r.live,r.fixed⟩
  · rw [h.test_pc,if_neg bad];rfl
  · unfold memory
    rw [keep.mem]
    exact h.saved
  · unfold memory
    rw [keep.mem]
    exact Answer.reject h.effect (h.invalid bad)

theorem Back.passed (h : Back l base fast a s c i) (ok : s.readReg64 .x0 = 0) :
    Next l base fast a (tested c s) c i := by
  have keep := test_preserves c s
  have r : Progress l fast a s (c.prior + (i.val+1)) := ⟨h.regs,h.saved,h.effect,h.success ok⟩
  exact ⟨by rw [h.test_pc,if_pos ok],r.keep keep.toSteady,h.cursor.keep keep⟩

theorem increment (i : Fin c.count) :
    (BitVec.ofNat 64 i.val + 1#64).toNat = i.val+1 := by
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt i.isLt c.length_bound.2)

theorem Next.advance (h : Next l base fast a s c i) : Loop l base fast a (bumped c s) c (i.val+1) := by
  have keep := bump_preserves c s
  refine ⟨?_,h.progress.keep keep,h.cursor.next keep ?_⟩
  · simp only [bumped,h.cursor.count,increment,h.pc,BitVec.add_assoc]
    split <;> cases c <;> rfl

  · change s.readReg64 .x24 + 1#64 = _
    rw [h.cursor.count,BitVec.ofNat_add]

#print axioms AtCall.back
#print axioms Back.test_pc
#print axioms Back.failed
#print axioms Back.passed
#print axioms increment
#print axioms Next.advance

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
