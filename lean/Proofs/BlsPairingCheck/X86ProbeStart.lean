import Proofs.BlsPairingCheck.X86ProbeCode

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

structure Reading (q : Probe) (l : Layout) (i j : Nat) (s : X86.Cpu) : Prop where
  addr : s.regs.get .rcx = word (q.base l i) j
  value : s.regs.get .rax = reduceWords (memory s) (q.base l i) j

def setupEvents (q : Probe) (s : X86.Cpu) : Trace := observations (probeStart q) s

omit [FeatureProfile] in
theorem setup_zero (q : Probe) (p : Pointers l i n k s) (live : s.ms = none)
    (pc : s.rip = start.rip + BitVec.ofNat 64 (probeAt q)) :
    let t := execute (probeStart q) s
    Preserved s t ∧ t.rip = start.rip + BitVec.ofNat 64 (readAt q) ∧ memory t = memory s ∧
    Pointers l i n k t ∧ Reading q l i 0 t := by
  dsimp only
  obtain ⟨work,output,remn,cur,num⟩ := p
  cases q <;> simp only [probeAt] at pc
  all_goals simp only [probeStart,zero,List.cons_append,List.nil_append,List.take_succ_cons,List.take_zero,
    clear,execute,List.foldl_cons,List.foldl_nil]
  all_goals rw [step_lea _ _ _ live rfl,Crypto.HMACSHA256.X86_64.xor_accumulator _ (by exact live)]
  all_goals refine ⟨⟨?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [Cpu.undefBit,Regs.get_set_ne,Ea.offset,fromReg,Value.writeView_q,
    word,reduceWords,work,output,remn,cur,num,pc,Probe.base,readAt,BitVec.add_assoc]
  all_goals rfl

omit [FeatureProfile] in
theorem setup_bound (q : Probe) (s : X86.Cpu) :
    (setupEvents q s).length ≤ 3 := by
  cases q <;> exact (by decide : 2 ≤ 3)

omit [FeatureProfile] in
theorem setup_public (q : Probe) (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    setupEvents q s = setupEvents q t := by
  cases s
  cases t
  simp only at pc ls lt
  subst_vars
  cases q <;> rfl

theorem Cursor.start_read (h : Cursor start auth l (probeAt q) i n k s) :
    let t := execute (probeStart q) s
    Across start auth l i n k (readAt q) s (setupEvents q s) t ∧ Reading q l i 0 t := by
  have eff := setup_zero q h.ptrs h.active.live h.pc
  have grants : Crypto.BlsFp12CyclotomicPow.X86_64.Grants auth (probeStart q) s := by
    cases q <;> exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have run : Path start auth s (setupEvents q s) (execute (probeStart q) s) :=
    .wrapper (scalar_observations (probe_checked q).1 h.pc grants (eff.1.live.trans h.active.live) h.active.placed)
  have imp : Impact l (stack start) (memory s) (memory (execute (probeStart q) s)) := by
    rw [eff.2.2.1]
    exact .refl _ _ _
  have step : Motion start auth l s (setupEvents q s) (execute (probeStart q) s) :=
    ⟨run,h.active.advance run eff.1 imp.keeps,eff.1,imp⟩
  exact ⟨⟨step,eff.2.2.1,h.advance step eff.2.1 eff.2.2.2.1⟩,eff.2.2.2.2⟩

#print axioms setup_zero
#print axioms setup_bound
#print axioms setup_public
#print axioms Cursor.start_read

end Crypto.BlsPairingCheck.X86_64
