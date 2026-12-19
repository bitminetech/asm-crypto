import Proofs.KzgTrustedSetupOfBytes.X86Select

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout v} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)
open Wrapper (tested bumped testLog bumpLog test_linked bump_linked)

structure Back (l : Layout v) (base : Val) (a s : Cpu) (c : Series) (i : Fin c.count) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (returnPC c)
  regs : Registers l a s
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  effect : Effect l.out (stack a) (memory a) (memory s)
  cursor : Cursor l s c i.val
  success : s.regs.get .rax = 0 → Prefix v l.out (memory s) (c.prior + (i.val+1))
  invalid : s.regs.get .rax ≠ 0 → ∀ q, ¬Decoded v q

structure Next (l : Layout v) (base : Val) (a s : Cpu) (c : Series) (i : Fin c.count) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (bumpPC c)
  progress : Progress l a s (c.prior + (i.val+1))
  cursor : Cursor l s c i.val

theorem AtCall.back (p : Entry l base fast auth a) (h : AtCall l base a s c i)
    (pc : t.rip = base + BitVec.ofNat 64 (returnPC c)) (r : Registers l a t)
    (u : Cursor l t c i.val) (eff : ItemEffect (c := c) l (stack a) i (memory s) (memory t))
    (ok : Parsed v l.out (memory t) (c.position i) (t.regs.get .rax)) :
    Back l base a t c i :=
  ⟨pc,r,h.progress.saved.trans eff.saved,h.progress.effect.trans (eff.effect p.inputs.valid),u,
    fun z => (h.progress.update p r eff (ok.1 z)).points,ok.2⟩

theorem Back.test_pc (h : Back l base a s c i) :
    (tested c s).rip = base + (if s.regs.get .rax = 0 then BitVec.ofNat 64 (bumpPC c) else 281#64) := by
  simp only [tested,h.pc,BitVec.add_assoc]
  split <;> cases c <;> rfl

theorem Back.failed (h : Back l base a s c i) (bad : s.regs.get .rax ≠ 0) :
    Ready l base .invalid a (tested c s) := by
  have keep := test_preserves c s h.regs.live
  have r := h.regs.keep keep.toSteady
  refine ⟨?_,r.sp,?_,?_,r.live⟩
  · rw [h.test_pc,if_neg bad];rfl
  · unfold memory
    rw [keep.mem]
    exact h.saved
  · unfold memory
    rw [keep.mem]
    exact Answer.reject h.effect (h.invalid bad)

theorem Back.passed (h : Back l base a s c i) (ok : s.regs.get .rax = 0) :
    Next l base a (tested c s) c i := by
  have keep := test_preserves c s h.regs.live
  have r : Progress l a s (c.prior + (i.val+1)) := ⟨h.regs,h.saved,h.effect,h.success ok⟩
  exact ⟨by rw [h.test_pc,if_pos ok],r.keep keep.toSteady,h.cursor.keep keep⟩

theorem increment (i : Fin c.count) :
    (BitVec.ofNat 64 i.val + 1#64).toNat = i.val+1 := by
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt i.isLt c.length_bound.2)

theorem Next.advance (h : Next l base a s c i) : Loop l base a (bumped c s) c (i.val+1) := by
  have keep := bump_preserves c s h.progress.regs.live
  refine ⟨?_,h.progress.keep keep,h.cursor.next keep ?_⟩
  · simp only [bumped,h.cursor.count,increment,h.pc,BitVec.add_assoc]
    split <;> cases c <;> rfl

  · simp only [bumped,Regs.get_set_same,h.cursor.count,BitVec.ofNat_add]

#print axioms AtCall.back
#print axioms Back.test_pc
#print axioms Back.failed
#print axioms Back.passed
#print axioms increment
#print axioms Next.advance

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
