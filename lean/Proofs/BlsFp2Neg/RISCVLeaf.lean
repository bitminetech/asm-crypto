import Proofs.BlsFpNeg.RISCV64Result
import Proofs.BlsFpNeg.RISCV64Replay
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFp2NegLeafDecode
import Proofs.ModularAdd.RISCVAccess

namespace Crypto.BlsFp2Neg.RISCV64.Coefficient

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.X25519.Add (Word)
open Crypto.AES128CTR.RISCV64 (Op DataGrants runDecoded run_core run_append observations observations_append data_grants_append)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants sized_phase_public publicPath)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment CheckedSailImage)
open Crypto.BlsFpNeg (riscvInstructions riscvModulusOffset)
open Crypto.BlsFpNeg.RISCV64 (front locate prepare tailCode program phases prepare_shape prepare_effect front_frame)
open Crypto.RISCV64.SailPort

def tableAddr (base : Word) : Word := base + BitVec.ofNat 64 riscvModulusOffset
abbrev inputCode : List Op := front.map .core
abbrev addressCode : List Op := locate.map .core
abbrev outputCode : List Op := tailCode.map .core
abbrev code : List Op := program.map .core

private theorem split_code : code = inputCode ++ (addressCode ++ outputCode) := by
  simp [code, inputCode, addressCode, outputCode, phases, List.map_append, List.append_assoc]

set_option maxRecDepth 10000 in
theorem checked_image : checkFragment riscvInstructions 0 code = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem sail_image : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp2negleafDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp2negleafDecodeStartsComplete]
  exact List.mem_range.mpr fits

private theorem checked_windows :
    sizedPhaseChecked 48 [11] [] inputCode = true ∧
    sizedPhaseChecked 48 [] [] addressCode = true ∧
    sizedPhaseChecked 48 [11] [10] outputCode = true := by decide +kernel

private def beforeBody (s : CPU) : CPU := runDecoded addressCode (runDecoded inputCode s)

private theorem entry_registers (s : CPU) :
    let out := beforeBody s
    out.mem = s.mem ∧ out.pc = s.pc + 56#64 ∧
      out.reg 11#5 = tableAddr s.pc ∧ out.reg 10#5 = s.reg 10#5 := by
  rw [beforeBody, ← run_append, ← List.map_append, ← prepare_shape, run_core]
  obtain ⟨_, _, table, _, dst, _, memory, pc⟩ := prepare_effect s
  exact ⟨memory, pc, table, dst⟩

structure CallGrants (s : CPU) : Prop where
  input : ∀ offset, offset % 8 = 0 → offset + 8 ≤ 48 →
    (Access.read (s.reg 11#5 + BitVec.ofNat 64 offset) .double).permitted s.mem = true
  pool : ∀ offset, offset % 8 = 0 → offset + 8 ≤ 48 →
    (Access.read (tableAddr s.pc + BitVec.ofNat 64 offset) .double).permitted s.mem = true
  result : ∀ offset, offset % 8 = 0 → offset + 8 ≤ 48 →
    (Access.write (s.reg 10#5 + BitVec.ofNat 64 offset) .double).permitted s.mem = true

theorem call_grants {s : CPU} (rights : CallGrants s) : DataGrants code s := by
  have input : SizedWindows 48 [11] [] s := by
    refine ⟨?_, by simp⟩
    intro r member
    have r11 : r = 11#5 := by simpa using member
    subst r
    exact rights.input
  have output : SizedWindows 48 [11] [10] (beforeBody s) := by
    constructor
    · intro r member j aligned fits
      have r11 : r = 11#5 := by simpa using member
      subst r
      rw [(entry_registers s).1, (entry_registers s).2.2.1]
      exact rights.pool j aligned fits
    · intro r member j aligned fits
      have r10 : r = 10#5 := by simpa using member
      subst r
      rw [(entry_registers s).1, (entry_registers s).2.2.2]
      exact rights.result j aligned fits
  have noMemory : SizedWindows 48 [] [] (runDecoded inputCode s) := ⟨by simp, by simp⟩
  rw [split_code, data_grants_append, data_grants_append]
  exact ⟨sized_phase_grants input checked_windows.1,
    sized_phase_grants noMemory checked_windows.2.1, sized_phase_grants output checked_windows.2.2⟩

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  input : s.reg 11#5 = t.reg 11#5
  output : s.reg 10#5 = t.reg 10#5
  link : s.reg 1#5 = t.reg 1#5
  stack : s.reg 2#5 = t.reg 2#5

private theorem front_pc (s : CPU) : (runDecoded inputCode s).pc = s.pc + 46#64 := by
  rw [run_core]
  exact (front_frame s).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
theorem public_trace {s t : CPU} (same : SamePublic s t) : observations code s = observations code t := by
  have first := sized_phase_public checked_windows.1 (by decide +kernel) same.pc (by
    intro r member
    change r ∈ ([11] : List Reg) at member
    have r11 : r = 11#5 := by simpa using member
    subst r
    exact same.input)
  have locatePC : (runDecoded inputCode s).pc = (runDecoded inputCode t).pc := by
    rw [front_pc, front_pc, same.pc]
  have address := sized_phase_public checked_windows.2.1 (by decide +kernel) locatePC (by
    intro r member
    change r ∈ ([] : List Reg) at member
    simp at member)
  have bodyPC : (beforeBody s).pc = (beforeBody t).pc := by
    rw [(entry_registers s).2.1, (entry_registers t).2.1, same.pc]
  have second := sized_phase_public checked_windows.2.2 (by decide +kernel) bodyPC (by
    intro r member
    change r ∈ ([11, 10] : List Reg) at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change (beforeBody s).reg 11#5 = (beforeBody t).reg 11#5
      rw [(entry_registers s).2.2.1, (entry_registers t).2.2.1, same.pc]
    · change (beforeBody s).reg 10#5 = (beforeBody t).reg 10#5
      rw [(entry_registers s).2.2.2, (entry_registers t).2.2.2, same.output])
  simp only [split_code, observations_append]
  exact congrArg₂ List.append first (congrArg₂ List.append address second)

end Crypto.BlsFp2Neg.RISCV64.Coefficient
