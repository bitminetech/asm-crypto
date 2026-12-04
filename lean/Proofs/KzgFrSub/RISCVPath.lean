import Proofs.KzgFrSub.RISCVSerial
import Proofs.ModularAdd.RISCVSail

namespace Crypto.Kzg.FrSub.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.RISCV64 (readLimbs Windows phaseChecked phase_grants phase_public publicPath)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations linear_run_pc)

abbrev code : List Op := lift program

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem checked_image :
    Crypto.P256.ModAdd.RISCV64.Linked.checkFragment riscvInstructions 0 code = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem sail_image : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply kzgfrsubDecodeAtStarts machine profile offset
  rw [← Option.some.inj kzgfrsubDecodeStartsComplete]
  exact List.mem_range.mpr fits

private def reduced (s : CPU) : CPU := execute difference s
private def addressed (s : CPU) : CPU := execute locate (reduced s)
private def corrected (s : CPU) : CPU := execute correction (addressed s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem phases :
    phaseChecked [11, 12] [] (lift difference) = true ∧
    phaseChecked [] [] (lift locate) = true ∧
    phaseChecked [11] [] (lift correction) = true ∧
    phaseChecked [] [10] (lift stores) = true := by decide +kernel

private theorem frames (s : CPU) :
    (addressed s).mem = s.mem ∧ (addressed s).reg 11#5 = constantAddr s.pc ∧
    (corrected s).mem = s.mem ∧ (corrected s).reg 10#5 = s.reg 10#5 := by
  let diff := subLimbs (readLimbs s.mem (s.reg 11#5)) (readLimbs s.mem (s.reg 12#5))
  obtain ⟨value, borrow, mem, pc, ptr, _⟩ := difference_effect s
  obtain ⟨_, addr, mask, carry, addressMem, addressPtr, _⟩ := locate_effect (reduced s) diff.2 borrow
  obtain ⟨_, correctionMem, correctionPtr, _⟩ := correction_effect (addressed s) diff.2 mask carry
  have loc : (addressed s).reg 11#5 = constantAddr s.pc := by
    change (execute locate (reduced s)).reg 11#5 = _
    rw [addr]
    unfold reduced
    rw [pc]
    simp only [constantAddr, BitVec.add_assoc]
    rfl
  exact ⟨addressMem.trans mem, loc, correctionMem.trans (addressMem.trans mem),
    correctionPtr.trans (addressPtr.trans ptr)⟩

structure CallGrants (s : CPU) : Prop where
  left : ∀ off, off % 8 = 0 → off + 8 ≤ 32 → (Access.read (s.reg 11#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  right : ∀ off, off % 8 = 0 → off + 8 ≤ 32 → (Access.read (s.reg 12#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  pool : ∀ off, off % 8 = 0 → off + 8 ≤ 32 → (Access.read (constantAddr s.pc + BitVec.ofNat 64 off) .double).permitted s.mem = true
  result : ∀ off, off % 8 = 0 → off + 8 ≤ 32 → (Access.write (s.reg 10#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem call_grants {s : CPU} (grants : CallGrants s) : DataGrants code s := by
  obtain ⟨pDiff, pLocate, pCorrect, pStore⟩ := phases
  have input : Windows [11, 12] [] s := by
    refine ⟨?_, by simp⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact grants.left
    · exact grants.right
  have noData : Windows [] [] (reduced s) := ⟨by simp, by simp⟩
  have constants : Windows [11] [] (addressed s) := by
    refine ⟨?_, by simp⟩
    intro r member off align fit
    have eq : r = 11#5 := by simpa using member
    subst r
    rw [(frames s).1, (frames s).2.1]
    exact grants.pool off align fit
  have output : Windows [] [10] (corrected s) := by
    refine ⟨by simp, ?_⟩
    intro r member off align fit
    have eq : r = 10#5 := by simpa using member
    subst r
    rw [(frames s).2.2.1, (frames s).2.2.2]
    exact grants.result off align fit
  simp only [code, program, lift, List.map_append, List.append_assoc, Crypto.AES128CTR.RISCV64.data_grants_append,
    execute_lift]
  exact ⟨phase_grants input pDiff, phase_grants noData pLocate, phase_grants constants pCorrect, phase_grants output pStore⟩

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  left : s.reg 11#5 = t.reg 11#5
  right : s.reg 12#5 = t.reg 12#5
  output : s.reg 10#5 = t.reg 10#5
  link : s.reg 1#5 = t.reg 1#5
  stack : s.reg 2#5 = t.reg 2#5

private theorem phase_pcs (s : CPU) :
    (reduced s).pc = s.pc + BitVec.ofNat 64 (((lift difference).map Op.width).sum) ∧
    (addressed s).pc = (reduced s).pc + BitVec.ofNat 64 (((lift locate).map Op.width).sum) ∧
    (corrected s).pc = (addressed s).pc + BitVec.ofNat 64 (((lift correction).map Op.width).sum) := by
  have first := linear_run_pc (lift difference) s (by decide +kernel)
  have second := linear_run_pc (lift locate) (reduced s) (by decide +kernel)
  have third := linear_run_pc (lift correction) (addressed s) (by decide +kernel)
  simpa only [reduced, addressed, corrected, execute_lift] using (And.intro first (And.intro second third))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem public_trace {s t : CPU} (same : SamePublic s t) : observations code s = observations code t := by
  obtain ⟨pDiff, pLocate, pCorrect, pStore⟩ := phases
  have afterDiff : (reduced s).pc = (reduced t).pc := by rw [(phase_pcs s).1, (phase_pcs t).1, same.pc]
  have afterLocate : (addressed s).pc = (addressed t).pc := by rw [(phase_pcs s).2.1, (phase_pcs t).2.1, afterDiff]
  have afterCorrection : (corrected s).pc = (corrected t).pc := by rw [(phase_pcs s).2.2, (phase_pcs t).2.2, afterLocate]
  have first := phase_public pDiff (by decide +kernel) same.pc (by
    intro r member
    change r ∈ ([11, 12] ++ [] : List Reg) at member
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    exacts [same.left, same.right])
  have second := phase_public pLocate (by decide +kernel) afterDiff (by
    intro r member
    change r ∈ ([] : List Reg) at member
    contradiction)
  have third := phase_public pCorrect (by decide +kernel) afterLocate (by
    intro r member
    change r ∈ ([11] : List Reg) at member
    have eq : r = 11#5 := by simpa using member
    subst r
    rw [(frames s).2.1, (frames t).2.1, same.pc])
  have fourth := phase_public pStore (by decide +kernel) afterCorrection (by
    intro r member
    change r ∈ ([10] : List Reg) at member
    have eq : r = 10#5 := by simpa using member
    subst r
    rw [(frames s).2.2.2, (frames t).2.2.2, same.output])
  simpa only [code, program, lift, List.map_append, List.append_assoc, Crypto.AES128CTR.RISCV64.observations_append,
    execute_lift, reduced, addressed, corrected] using
    congrArg₂ List.append first (congrArg₂ List.append second (congrArg₂ List.append third fourth))

end Crypto.Kzg.FrSub.RISCV64
