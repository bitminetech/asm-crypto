import Proofs.KzgTrustedSetupOfBytes.RISCVRevLink

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift)
open Crypto.Poly1305.RISCV64 (CodeGrants Op execute observations)
open Crypto.KzgTrustedSetupOfBytes.Image

open Crypto.BlsXmd.RISCV64 (ld li)
open Crypto.KzgBitReversal (Index reversed reverseWordLoop appendBit)

def revLog (base : Addr) : Nat → List (List Access)
  | 0 => checkLog (base+84)
  | n+1 => (checkLog (base+84) ++ bodyLog (base+86)) ++ revLog base n

theorem rev_length (base : Addr) (n : Nat) : (revLog base n).length = 7*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [revLog,List.length_append,ih]
    change 7 + _ = _
    omega

theorem rev_run {base : Addr} (n : Nat) (small : n ≤ 12) (s : CPU) (h : SourceImage base s)
    (pc : s.pc = base + 84#64) (count : s.reg 13 = BitVec.ofNat 64 n) :
    ∃ t, Replay base s (revLog base n) t ∧ t.pc = base + 102#64 ∧ Stable s t ∧
      t.reg 14 = reverseWordLoop n (s.reg 12) (s.reg 14) := by
  induction n generalizing s with
  | zero =>
    have a := rev_check_linked s pc h
    rw [pc] at a
    refine ⟨_,a,?_,⟨rfl,fun _ _ _ _ _ => rfl⟩,rfl⟩
    simp (config := {decide := true}) [revCheck,pc,BitVec.add_assoc,show s.reg 13#5 = 0#64 from count]
  | succ n ih =>
    have nz : s.reg 13#5 ≠ 0#64 := by
      change s.reg 13 ≠ 0#64
      intro eq
      rw [count,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at eq
      simp at eq
    have a := rev_check_linked s pc h
    have loop : (revCheck s).pc = base + 86#64 := by
      simp [revCheck,nz,pc,BitVec.add_assoc]
    have b := rev_body_linked _ loop (h.same rfl)
    have back : (revBody (revCheck s)).pc = base + 84#64 := by
      change (revCheck s).pc - 2 = _
      rw [loop,BitVec.sub_eq_add_neg,BitVec.add_assoc]
      rfl
    obtain ⟨src,k,acc⟩ := cycle_effect s
    have dec : (revBody (revCheck s)).reg 13 = BitVec.ofNat 64 n := by
      rw [k,count,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ 1#64
    have kept := cycle_stable s
    obtain ⟨t,run,pos,same,out⟩ := ih (by omega) _ (h.same kept.mem) back dec
    rw [pc] at a
    rw [loop] at b
    rw [src,acc] at out
    exact ⟨t,(a.append b).append run,pos,kept.trans same,out⟩

theorem reverse_run {base : Addr} (s : CPU) (h : SourceImage base s)
    (pc : s.pc = base + 78#64) {i : Index 12} (counter : s.reg 22 = BitVec.ofNat 64 i.val) :
    ∃ t, Replay base s (startLog (base+78) ++ revLog base 12) t ∧ t.pc = base+102#64 ∧
      Stable s t ∧ t.reg 14 = BitVec.ofNat 64 (reversed 12 i).val := by
  have begin := rev_start_linked s pc h
  rw [pc] at begin
  have a : (revStart s).pc = base + 84#64 := by simp [revStart,pc,BitVec.add_assoc]
  have regs : (revStart s).reg 12 = s.reg 22 ∧ (revStart s).reg 13 = 12 ∧ (revStart s).reg 14 = 0#64 := by
    simp (config := {decide := true}) [revStart,CPU.reg,CPU.put]
  obtain ⟨t,run,pos,same,out⟩ := rev_run 12 (by decide) _ (h.same (start_stable s).mem) a regs.2.1
  rw [regs.1,regs.2.2,counter,Series.reverse_loop] at out
  exact ⟨t,begin.append run,pos,(start_stable s).trans same,out⟩

#print axioms rev_length
#print axioms rev_run
#print axioms reverse_run

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper
