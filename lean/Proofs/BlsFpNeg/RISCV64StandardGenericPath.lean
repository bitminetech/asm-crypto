import Proofs.BlsFpNeg.RISCV64StandardGeneric
import Proofs.ModularAdd.RISCVSail
import Proofs.ModularAdd.RISCVAccess

namespace Crypto.BlsFpNeg.RISCV64.Standard.Actual
open Crypto.BlsFpNeg
open Crypto.BlsFpNeg.RISCV64.Standard
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants sized_phase_public)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_core run_append linear_run_pc)
open Crypto.Poly1305.RISCV64 (execute)

def prefixCode : List Op := entryMoves.map .core
def inputCode : List Op := front.map .core
def poolCode : List Op := locate.map .core
def bodyCode : List Op := body.map .core
def tailCode : List Op := [zeroStatus, Crypto.X25519.Add.RISCV64.scalar .ret 2] |>.map .core
def coreCode : List Op := inputCode ++ (poolCode ++ (bodyCode ++ tailCode))

theorem code_parts : genericCode = prefixCode ++ coreCode := by
  simp [genericCode, fullCode, program, prepare_shape, front, prefixCode, coreCode,
    inputCode, poolCode, bodyCode, tailCode, List.map_append, List.append_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem phases :
    sizedPhaseChecked 48 [] [] prefixCode = true ∧
    sizedPhaseChecked 48 [11] [] inputCode = true ∧
    sizedPhaseChecked 48 [] [] poolCode = true ∧
    sizedPhaseChecked 48 [11] [10] bodyCode = true ∧
    sizedPhaseChecked 48 [] [] tailCode = true := by decide +kernel

def callInput (s : CPU) := runDecoded prefixCode s
def afterInput (s : CPU) := runDecoded inputCode (callInput s)
def addressed (s : CPU) := runDecoded poolCode (afterInput s)
def finished (s : CPU) := runDecoded bodyCode (addressed s)

private theorem prefix_effect_generic (s : CPU) :
    (callInput s).reg 10#5 = s.reg 11#5 ∧ (callInput s).reg 11#5 = s.reg 10#5 ∧
    (callInput s).reg 1#5 = s.reg 1#5 ∧ (callInput s).reg 2#5 = s.reg 2#5 ∧
    (callInput s).mem = s.mem ∧ (callInput s).pc = s.pc + 6#64 := by
  simpa [callInput, prefixCode, run_core] using prefix_effect s

private theorem input_effect_generic (s : CPU) :
    (afterInput s).pc = (callInput s).pc + 46 ∧
    (afterInput s).reg 10#5 = (callInput s).reg 10#5 ∧
    (afterInput s).reg 1#5 = (callInput s).reg 1#5 ∧
    (afterInput s).reg 2#5 = (callInput s).reg 2#5 ∧
    (afterInput s).mem = (callInput s).mem := by
  simpa [afterInput, inputCode, run_core] using front_frame (callInput s)

private theorem addressed_shape (s : CPU) : addressed s = execute prepare (callInput s) := by
  simp only [addressed, afterInput, inputCode, poolCode, run_core, prepare_shape,
    Crypto.X25519.Add.RISCV64.execute_append]

private theorem address_effect_generic (s : CPU) :
    (addressed s).reg 11#5 = s.pc + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.riscvModulusOffset ∧
    (addressed s).reg 10#5 = s.reg 11#5 ∧ (addressed s).mem = s.mem ∧
    (addressed s).reg 1#5 = s.reg 1#5 := by
  obtain ⟨_, _, table, _, dst, link, mem, _⟩ := prepare_effect (callInput s)
  obtain ⟨pDst, _, pLink, _, pMem, pPc⟩ := prefix_effect_generic s
  rw [addressed_shape]
  refine ⟨?_, dst.trans pDst, mem.trans pMem, link.trans pLink⟩
  rw [table, pPc]
  simp [riscvModulusOffset, Crypto.BlsFpNeg.StandardImage.riscvModulusOffset, BitVec.add_assoc]

structure EntryGrants (s : CPU) : Prop where
  input : ∀ off, off % 8 = 0 → off + 8 ≤ 48 →
    (Access.read (s.reg 10#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  pool : ∀ off, off % 8 = 0 → off + 8 ≤ 48 →
    (Access.read (s.pc + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.riscvModulusOffset + BitVec.ofNat 64 off) .double).permitted s.mem = true
  result : ∀ off, off % 8 = 0 → off + 8 ≤ 48 →
    (Access.write (s.reg 11#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true

theorem entry_grants {s : CPU} (g : EntryGrants s) : DataGrants genericCode s := by
  obtain ⟨pPrefix, pInput, pPool, pBody, pTail⟩ := phases
  have pre : DataGrants prefixCode s :=
    sized_phase_grants (⟨by simp, by simp⟩ : SizedWindows 48 [] [] s) pPrefix
  have inputWindows : SizedWindows 48 [11] [] (callInput s) := by
    refine ⟨?_, by simp⟩
    intro r member off align fit
    have eq : r = 11#5 := by simpa using member
    subst r
    rw [(prefix_effect_generic s).2.1, (prefix_effect_generic s).2.2.2.2.1]
    exact g.input off align fit
  have inputGrant : DataGrants inputCode (callInput s) := sized_phase_grants inputWindows pInput
  have poolGrant : DataGrants poolCode (afterInput s) :=
    sized_phase_grants (⟨by simp, by simp⟩ : SizedWindows 48 [] [] (afterInput s)) pPool
  have bodyWindows : SizedWindows 48 [11] [10] (addressed s) := by
    refine ⟨?_, ?_⟩
    · intro r member off align fit
      have eq : r = 11#5 := by simpa using member
      subst r
      rw [(address_effect_generic s).1, (address_effect_generic s).2.2.1]
      exact g.pool off align fit
    · intro r member off align fit
      have eq : r = 10#5 := by simpa using member
      subst r
      rw [(address_effect_generic s).2.1, (address_effect_generic s).2.2.1]
      exact g.result off align fit
  have bodyGrant : DataGrants bodyCode (addressed s) := sized_phase_grants bodyWindows pBody
  have tailGrant : DataGrants tailCode (finished s) :=
    sized_phase_grants (⟨by simp, by simp⟩ : SizedWindows 48 [] [] (finished s)) pTail
  rw [code_parts]
  simp only [coreCode, Crypto.AES128CTR.RISCV64.data_grants_append]
  exact ⟨pre, inputGrant, poolGrant, bodyGrant, tailGrant⟩

structure EntryPublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  input : s.reg 10#5 = t.reg 10#5
  result : s.reg 11#5 = t.reg 11#5
  link : s.reg 1#5 = t.reg 1#5
  stack : s.reg 2#5 = t.reg 2#5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem entry_public {s t : CPU} (same : EntryPublic s t) :
    observations genericCode s = observations genericCode t := by
  obtain ⟨pPrefix, pInput, pPool, pBody, pTail⟩ := phases
  have prefixPC : (callInput s).pc = (callInput t).pc := by
    rw [(prefix_effect_generic s).2.2.2.2.2, (prefix_effect_generic t).2.2.2.2.2, same.pc]
  have inputPC : (afterInput s).pc = (afterInput t).pc := by
    rw [(input_effect_generic s).1, (input_effect_generic t).1, prefixPC]
  have poolPC : (addressed s).pc = (addressed t).pc := by
    have left := linear_run_pc poolCode (afterInput s) (by decide +kernel)
    have right := linear_run_pc poolCode (afterInput t) (by decide +kernel)
    change (addressed s).pc = _ at left
    change (addressed t).pc = _ at right
    rw [left, right, inputPC]
  have bodyPC : (finished s).pc = (finished t).pc := by
    have left := linear_run_pc bodyCode (addressed s) (by decide +kernel)
    have right := linear_run_pc bodyCode (addressed t) (by decide +kernel)
    change (finished s).pc = _ at left
    change (finished t).pc = _ at right
    rw [left, right, poolPC]
  have first := sized_phase_public pPrefix (by decide +kernel) same.pc (by
    intro r member; change r ∈ ([] : List Reg) at member; contradiction)
  have second := sized_phase_public pInput (by decide +kernel) prefixPC (by
    intro r member
    change r ∈ ([11] : List Reg) at member
    have eq : r = 11#5 := by simpa using member
    subst r
    rw [(prefix_effect_generic s).2.1, (prefix_effect_generic t).2.1, same.input])
  have third := sized_phase_public pPool (by decide +kernel) inputPC (by
    intro r member; change r ∈ ([] : List Reg) at member; contradiction)
  have fourth := sized_phase_public pBody (by decide +kernel) poolPC (by
    intro r member
    change r ∈ ([11, 10] : List Reg) at member
    rcases List.mem_cons.mp member with eq | rest
    · subst r
      change (addressed s).reg 11#5 = (addressed t).reg 11#5
      rw [(address_effect_generic s).1, (address_effect_generic t).1, same.pc]
    · have eq : r = 10#5 := by simpa only [List.mem_singleton] using rest
      subst r
      rw [(address_effect_generic s).2.1, (address_effect_generic t).2.1, same.result])
  have fifth := sized_phase_public pTail (by decide +kernel) bodyPC (by
    intro r member; change r ∈ ([] : List Reg) at member; contradiction)
  rw [code_parts]
  simp only [coreCode, Crypto.AES128CTR.RISCV64.observations_append]
  exact congrArg₂ List.append first (congrArg₂ List.append second
    (congrArg₂ List.append third (congrArg₂ List.append fourth fifth)))

#print axioms entry_public
#print axioms entry_grants
#print axioms phases
end Crypto.BlsFpNeg.RISCV64.Standard.Actual
