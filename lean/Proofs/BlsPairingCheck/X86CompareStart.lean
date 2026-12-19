import Proofs.BlsPairingCheck.X86CompareCode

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

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)

def checkEvents (s : X86.Cpu) : Trace := observations checkStart s

omit [FeatureProfile] in
theorem compare_setup (p : Pointers l i n k s) (live : s.ms = none) (pc : s.rip = start.rip + 943#64) :
    let t := execute checkStart s
    Preserved s t ∧ t.rip = start.rip + 962#64 ∧ memory t = memory s ∧
    Pointers l i n k t ∧ Comparing l (oneBase start.rip) 0 t := by
  dsimp only
  obtain ⟨work,output,remn,cur,num⟩ := p
  simp only [checkStart,compareOne,clear,List.cons_append,List.nil_append,List.take_succ_cons,
    List.take_zero,execute,List.foldl_cons,List.foldl_nil]
  rw [step_lea _ _ _ live rfl,step_lea .q .rcx _ (by exact live) rfl,step_lea .q .rdx _ (by exact live) rfl,
    Crypto.HMACSHA256.X86_64.xor_accumulator _ (by exact live)]
  refine ⟨⟨?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [Cpu.undefBit,Regs.get_set_ne,Ea.offset,fromReg,Value.writeView_q,
    word,differences,work,output,remn,cur,num,pc,oneBase,Layout.temp,BitVec.add_assoc]
  all_goals rfl

omit [FeatureProfile] in
theorem check_limit (s : X86.Cpu) : (checkEvents s).length ≤ 7 :=
  (by decide : 4 ≤ 7)

omit [FeatureProfile] in
theorem check_public (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    checkEvents s = checkEvents t := by
  cases s
  cases t
  simp only at pc ls lt
  subst_vars
  rfl

theorem Cursor.start_check (h : Cursor start auth l 943 i n k s) :
    let t := execute checkStart s
    Across start auth l i n k 962 s (checkEvents s) t ∧ Comparing l (oneBase start.rip) 0 t := by
  have eff := compare_setup (start := start) h.ptrs h.active.live h.pc
  have grants : Crypto.BlsFp12CyclotomicPow.X86_64.Grants auth checkStart s :=
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have run : Path start auth s (checkEvents s) (execute checkStart s) :=
    .wrapper (scalar_observations comparison_checked.1 h.pc grants (eff.1.live.trans h.active.live) h.active.placed)
  have imp : Impact l (stack start) (memory s) (memory (execute checkStart s)) := by
    rw [eff.2.2.1]
    exact .refl _ _ _
  have step : Motion start auth l s (checkEvents s) (execute checkStart s) :=
    ⟨run,h.active.advance run eff.1 imp.keeps,eff.1,imp⟩
  exact ⟨⟨step,eff.2.2.1,h.advance step eff.2.1 eff.2.2.2.1⟩,eff.2.2.2.2⟩

#print axioms compare_setup
#print axioms check_limit
#print axioms check_public
#print axioms Cursor.start_check

end Crypto.BlsPairingCheck.X86_64
