import Proofs.BlsFpAdd.RISCVStandardSerial
import Proofs.ModularAdd.RISCVSail

namespace Crypto.BlsFpAdd.RISCV64.Standard

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.BlsFpSub.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants sized_phase_public publicPath)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations linear_run_pc run_core run_append)

private def diffCode : List Op := adds.map .core
private def poolCode : List Op := locate.map .core
private def adjustCode : List Op :=
  borrows.map .core ++ [invertBorrow] ++ (planMask ++ correction).map .core
private def finishCode : List Op := (stores.take 6).map .core
private def tailCode : List Op := (stores.drop 6).map .core
private def endCode : List Op := finishCode ++ tailCode


private abbrev runOps := Crypto.P256.ModAdd.RISCV64.execute

private theorem code_parts : code = diffCode ++ (poolCode ++ (adjustCode ++ endCode)) := by
  simp [code, diffCode, poolCode, adjustCode, finishCode, tailCode, endCode, stores, List.map_append, List.append_assoc]

private def subtracted (s : CPU) : CPU := runOps diffCode s
private def addressed (s : CPU) : CPU := runOps poolCode (subtracted s)
private def corrected (s : CPU) : CPU := runOps adjustCode (addressed s)
private def stored (s : CPU) : CPU := runOps finishCode (corrected s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem phases :
    sizedPhaseChecked 48 [11, 12] [] diffCode = true ∧
    sizedPhaseChecked 48 [] [] poolCode = true ∧
    sizedPhaseChecked 48 [11] [] adjustCode = true ∧
    sizedPhaseChecked 48 [] [10] finishCode = true ∧
    sizedPhaseChecked 48 [] [] tailCode = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem adjustment_frame (s : CPU) :
    (runOps adjustCode s).mem = s.mem ∧ (runOps adjustCode s).reg 10#5 = s.reg 10#5 := by
  change (Crypto.AES128CTR.RISCV64.runDecoded adjustCode s).mem = s.mem ∧
    (Crypto.AES128CTR.RISCV64.runDecoded adjustCode s).reg 10#5 = s.reg 10#5
  simp only [adjustCode, run_append, run_core, List.map_append]
  simp (config := {decide := true}) [Crypto.AES128CTR.RISCV64.runDecoded, invertBorrow,
    borrows, borrowFrom, planMask, correction, subtractMasked,
    Crypto.Poly1305.RISCV64.execute, Crypto.X25519.Add.RISCV64.scalar, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put]

private theorem frames (s : CPU) :
    (addressed s).mem = s.mem ∧ (addressed s).reg 11#5 = constantAddr s.pc ∧
    (corrected s).mem = s.mem ∧ (corrected s).reg 10#5 = s.reg 10#5 := by
  have first : subtracted s = execute adds s := run_core adds s
  have second : addressed s = execute locate (subtracted s) := run_core locate _
  obtain ⟨_, _, mem, pc, ptr, _, _⟩ := adds_effect s
  rw [← first] at mem pc ptr
  obtain ⟨_, _, _, addr, addressMem, addressPtr, _, _⟩ := locate_effect (subtracted s)
  rw [← second] at addr addressMem addressPtr
  obtain ⟨correctionMem, correctionPtr⟩ := adjustment_frame (addressed s)
  have loc : (addressed s).reg 11#5 = constantAddr s.pc := by
    rw [addr, pc]
    simp only [constantAddr, BitVec.add_assoc]
    rfl
  exact ⟨addressMem.trans mem, loc, correctionMem.trans (addressMem.trans mem),
    correctionPtr.trans (addressPtr.trans ptr)⟩

structure CallGrants (s : CPU) : Prop where
  left : ∀ off, off % 8 = 0 → off + 8 ≤ 48 → (Access.read (s.reg 11#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  right : ∀ off, off % 8 = 0 → off + 8 ≤ 48 → (Access.read (s.reg 12#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  pool : ∀ off, off % 8 = 0 → off + 8 ≤ 48 → (Access.read (constantAddr s.pc + BitVec.ofNat 64 off) .double).permitted s.mem = true
  result : ∀ off, off % 8 = 0 → off + 8 ≤ 48 → (Access.write (s.reg 10#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true

private theorem four_grants (a b c d : List Op) (s : CPU)
    (one : DataGrants a s) (two : DataGrants b (runOps a s))
    (three : DataGrants c (runOps b (runOps a s)))
    (four : DataGrants d (runOps c (runOps b (runOps a s)))) : DataGrants (a ++ (b ++ (c ++ d))) s := by
  simp only [Crypto.AES128CTR.RISCV64.data_grants_append]
  exact ⟨one, two, three, four⟩

attribute [local irreducible] diffCode poolCode adjustCode finishCode tailCode endCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem call_grants {s : CPU} (grants : CallGrants s) : DataGrants code s := by
  obtain ⟨pDiff, pLocate, pCorrect, pStore, pTail⟩ := phases
  have input : SizedWindows 48 [11, 12] [] s := by
    refine ⟨?_, by simp⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact grants.left
    · exact grants.right
  have noData : SizedWindows 48 [] [] (subtracted s) := ⟨by simp, by simp⟩
  have constants : SizedWindows 48 [11] [] (addressed s) := by
    refine ⟨?_, by simp⟩
    intro r member off align fit
    have eq : r = 11#5 := by simpa using member
    subst r
    rw [(frames s).1, (frames s).2.1]
    exact grants.pool off align fit
  have output : SizedWindows 48 [] [10] (corrected s) := by
    refine ⟨by simp, ?_⟩
    intro r member off align fit
    have eq : r = 10#5 := by simpa using member
    subst r
    rw [(frames s).2.2.1, (frames s).2.2.2]
    exact grants.result off align fit
  have first : DataGrants diffCode s := sized_phase_grants input pDiff
  have second : DataGrants poolCode (subtracted s) := sized_phase_grants noData pLocate
  have third : DataGrants adjustCode (addressed s) := sized_phase_grants constants pCorrect
  have fourth : DataGrants finishCode (corrected s) := sized_phase_grants output pStore
  have fifth : DataGrants tailCode (stored s) := sized_phase_grants (⟨by simp, by simp⟩ : SizedWindows 48 [] [] (stored s)) pTail
  have last : DataGrants endCode (corrected s) := by
    simp only [endCode, Crypto.AES128CTR.RISCV64.data_grants_append]
    exact ⟨fourth, fifth⟩
  have entire := four_grants diffCode poolCode adjustCode endCode s first second third last
  exact (congrArg (fun ops => DataGrants ops s) code_parts).mpr entire

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  left : s.reg 11#5 = t.reg 11#5
  right : s.reg 12#5 = t.reg 12#5
  output : s.reg 10#5 = t.reg 10#5
  link : s.reg 1#5 = t.reg 1#5
  stack : s.reg 2#5 = t.reg 2#5

attribute [local semireducible] diffCode poolCode adjustCode finishCode tailCode endCode in
private theorem phase_pcs (s : CPU) :
    (subtracted s).pc = s.pc + BitVec.ofNat 64 ((diffCode.map Op.width).sum) ∧
    (addressed s).pc = (subtracted s).pc + BitVec.ofNat 64 ((poolCode.map Op.width).sum) ∧
    (corrected s).pc = (addressed s).pc + BitVec.ofNat 64 ((adjustCode.map Op.width).sum) := by
  have first := linear_run_pc diffCode s (by decide +kernel)
  have second := linear_run_pc poolCode (subtracted s) (by decide +kernel)
  have third := linear_run_pc adjustCode (addressed s) (by decide +kernel)
  simpa only [subtracted, addressed, corrected] using (And.intro first (And.intro second third))

private theorem four_observations (a b c d : List Op) (s : CPU) :
    observations (a ++ (b ++ (c ++ d))) s =
      observations a s ++ (observations b (runOps a s) ++
        (observations c (runOps b (runOps a s)) ++
         observations d (runOps c (runOps b (runOps a s))))) := by
  simp only [Crypto.AES128CTR.RISCV64.observations_append]
  rfl

attribute [local semireducible] diffCode poolCode adjustCode finishCode tailCode endCode in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem public_trace {s t : CPU} (same : SamePublic s t) : observations code s = observations code t := by
  obtain ⟨pDiff, pLocate, pCorrect, pStore, pTail⟩ := phases
  have afterDiff : (subtracted s).pc = (subtracted t).pc := by rw [(phase_pcs s).1, (phase_pcs t).1, same.pc]
  have afterLocate : (addressed s).pc = (addressed t).pc := by rw [(phase_pcs s).2.1, (phase_pcs t).2.1, afterDiff]
  have afterCorrection : (corrected s).pc = (corrected t).pc := by rw [(phase_pcs s).2.2, (phase_pcs t).2.2, afterLocate]
  have first := sized_phase_public pDiff (by decide +kernel) same.pc (by
    intro r member
    change r ∈ ([11, 12] ++ [] : List Reg) at member
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    exacts [same.left, same.right])
  have second := sized_phase_public pLocate (by decide +kernel) afterDiff (by
    intro r member
    change r ∈ ([] : List Reg) at member
    contradiction)
  have third := sized_phase_public pCorrect (by decide +kernel) afterLocate (by
    intro r member
    change r ∈ ([11] : List Reg) at member
    have eq : r = 11#5 := by simpa using member
    subst r
    rw [(frames s).2.1, (frames t).2.1, same.pc])
  have fourth := sized_phase_public pStore (by decide +kernel) afterCorrection (by
    intro r member
    change r ∈ ([10] : List Reg) at member
    have eq : r = 10#5 := by simpa using member
    subst r
    rw [(frames s).2.2.2, (frames t).2.2.2, same.output])
  have storedPC : (stored s).pc = (stored t).pc := by
    have lhs := linear_run_pc finishCode (corrected s) (by decide +kernel)
    have rhs := linear_run_pc finishCode (corrected t) (by decide +kernel)
    change (stored s).pc = _ at lhs
    change (stored t).pc = _ at rhs
    rw [lhs, rhs, afterCorrection]
  have fifth := sized_phase_public pTail (by decide +kernel) storedPC (by intro r member; change r ∈ ([] : List Reg) at member; contradiction)
  have last : observations endCode (corrected s) = observations endCode (corrected t) := by
    simp only [endCode, Crypto.AES128CTR.RISCV64.observations_append]
    exact congrArg₂ List.append fourth fifth
  rw [code_parts, four_observations, four_observations]
  exact congrArg₂ List.append first (congrArg₂ List.append second (congrArg₂ List.append third last))

end Crypto.BlsFpAdd.RISCV64.Standard
