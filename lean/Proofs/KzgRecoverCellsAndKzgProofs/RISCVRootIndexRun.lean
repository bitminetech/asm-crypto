import Proofs.KzgRecoverCellsAndKzgProofs.RISCVRootIndexLink

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.RootIndex
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed)
open Crypto.KzgBitReversal (reverseWordLoop)
theorem rev_run {c : Context} (n : Nat) (small : n ≤ 12) (s : CPU) (h : Installed c s)
    (pc : s.pc = c.base + 444#64) (count : s.reg 13 = BitVec.ofNat 64 n) :
    ∃ t, Blocks.Path c s (revLog (c.base + 360#64) n) t ∧ t.pc = c.base + 462#64 ∧ Stable s t ∧
      t.reg 14 = reverseWordLoop n (s.reg 12) (s.reg 14) := by
  induction n generalizing s with
  | zero =>
    have a := rev_check_linked s pc h
    rw [pc] at a
    rw [revLog,BitVec.add_assoc]
    refine ⟨_,a,?_,⟨rfl,fun _ _ _ _ _ => rfl⟩,rfl⟩
    simp (config := {decide := true}) [revCheck,pc,BitVec.add_assoc,show s.reg 13#5 = 0#64 from count]
  | succ n ih =>
    have nz : s.reg 13#5 ≠ 0#64 := by
      change s.reg 13 ≠ 0#64
      intro eq
      rw [count,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at eq
      simp at eq
    have a := rev_check_linked s pc h
    have loop : (revCheck s).pc = c.base + 446#64 := by
      simp [revCheck,nz,pc,BitVec.add_assoc]
    have b := rev_body_linked _ loop (Blocks.sameImage h rfl)
    have back : (revBody (revCheck s)).pc = c.base + 444#64 := by
      change (revCheck s).pc - 2 = _
      rw [loop,BitVec.sub_eq_add_neg,BitVec.add_assoc]
      rfl
    obtain ⟨src,k,acc⟩ := cycle_effect s
    have dec : (revBody (revCheck s)).reg 13 = BitVec.ofNat 64 n := by
      rw [k,count,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ 1#64
    have kept := cycle_stable s
    obtain ⟨t,run,pos,same,out⟩ := ih (by omega) _ (Blocks.sameImage h kept.mem) back dec
    rw [pc] at a
    rw [loop] at b
    rw [src,acc] at out
    refine ⟨t,?_,pos,kept.trans same,out⟩
    rw [revLog,BitVec.add_assoc,BitVec.add_assoc]
    exact (a.append b).append run

#print axioms rev_run
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.RootIndex
