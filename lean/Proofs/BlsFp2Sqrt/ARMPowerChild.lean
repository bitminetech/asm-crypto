import Proofs.BlsFp2Sqrt.ARMPower
import Proofs.BlsFpPow.ARMWholePublic
import Proofs.BlsFpPow.ARMABI
import Proofs.BlsFp2Inverse.ARMStable

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (fieldValue read_field_agree)
open Crypto.BlsFp6Mul (toFp fromFp)
open Crypto.BlsFp12Mul.ARM64 (view_mem view_pc view_sp view_reg view_live restore_linked_path)
open Crypto.BlsFp2Inverse.ARM64 (Kept kept_of_abi)
open EthLib.Cryptography.Bls (Fp)

structure PowerResult (entry out : State) (exponent : Nat) : Prop where
  value : fieldValue out.mem (entry.readReg64 .x0) =
    fromFp (Fp.powNat (toFp (fieldValue entry.mem (entry.readReg64 .x1))) exponent)
  returns : out.pc = entry.readReg64 .lr
  stack : out.sp = entry.sp
  input : out.readReg64 .x20 = entry.readReg64 .x20
  output : out.readReg64 .x19 = entry.readReg64 .x19
  live : out.status = .Running
  kept : Kept entry out
  frame : ∀ p, ¬(BlsFpPow.ARM64.fullStack entry).Contains p →
    ¬(BlsFpPow.ARM64.outputArea entry).Contains p → out.mem.cells p = entry.mem.cells p

private theorem read_view (sc : BorrowScope) (s : State) (p : Address) :
    readWords (BlsFp12Mul.ARM64.view sc s).mem p = readWords s.mem p := by
  simp only [view_mem, readWords, BlsFp6Mul.RISCV64.restricted_read64]

theorem realize_power {base : Address} {entry child : State} {events : List InstructionObservation}
    (call : BlsFpPow.ARM64.Invocation (powerAt base))
    (readable : call.cpu = powerView base entry)
    (walk : LinkedExecution (BlsFpPow.ARM64.imageAt (powerAt base)) call.cpu events child)
    (result : BlsFpPow.ARM64.SerialResult call child) :
    ∃ out, LinkedExecution (imageAt base) entry events out ∧ PowerResult entry out call.exponentWords.value := by
  let scope := BlsFpPow.ARM64.scope (powerAt base) entry
  obtain ⟨out, path, viewed, outside⟩ := restore_linked_path (scope := scope) walk entry readable
  have returned := result.pc
  rw [viewed, readable, powerView, view_pc, view_reg] at returned
  have stack := result.stack
  rw [viewed, readable, powerView, view_sp, view_sp] at stack
  have x19 := result.saved (2 : Fin 12)
  have x20 := result.saved (3 : Fin 12)
  change child.readReg64 .x19 = call.cpu.readReg64 .x19 at x19
  change child.readReg64 .x20 = call.cpu.readReg64 .x20 at x20
  rw [viewed, readable, powerView, view_reg, view_reg] at x19 x20
  have value := result.result
  rw [viewed, readable, power_output, read_view] at value
  have input : BlsFpPow.ARM64.fpInput call = toFp (fieldValue entry.mem (entry.readReg64 .x1)) := by
    change toFp (readWords call.cpu.mem (BlsFpPow.ARM64.inputArea call.cpu).base).value = _
    rw [readable, power_input, power_read_words]
    rfl
  have numeric : BlsFpPow.ARM64.tableValue call call.exponentWords.value =
      fromFp (Fp.powNat (toFp (fieldValue entry.mem (entry.readReg64 .x1))) call.exponentWords.value) :=
    congrArg (fun x => fromFp (Fp.powNat x call.exponentWords.value)) input
  have awake := result.live
  rw [viewed, view_live] at awake
  have kept := kept_of_abi (BlsFpPow.ARM64.serial_abi call walk result)
  rw [viewed, readable] at kept
  have keptActual : Kept entry out := by
    refine ⟨?_, kept.vectors, kept.fpsr, kept.threadPointer⟩
    intro r chosen
    simpa only [powerView, view_reg] using kept.regs r chosen
  exact ⟨out, embed_power path, ⟨value.trans numeric, returned, stack, x20, x19, awake,
    keptActual, fun p stack output => outside p (fun h => h.elim output stack)⟩⟩

theorem power_pair {base : Address} {s t : State}
    {c d : BlsFpPow.ARM64.Invocation (powerAt base)}
    (left : c.cpu = powerView base s) (right : d.cpu = powerView base t)
    (shared : BlsFpPow.ARM64.SamePublic c d) :
    ∃ s' t' events, events.length ≤ BlsFpPow.ARM64.instructionBound ∧
      LinkedExecution (imageAt base) s events s' ∧ LinkedExecution (imageAt base) t events t' ∧
      PowerResult s s' c.exponentWords.value ∧ PowerResult t t' d.exponentWords.value := by
  obtain ⟨_, _, events, count, ps, pt, rs, rt⟩ := BlsFpPow.ARM64.whole_paired shared
  obtain ⟨leftOut, leftPath, leftResult⟩ := realize_power c left ps rs
  obtain ⟨rightOut, rightPath, rightResult⟩ := realize_power d right pt rt
  exact ⟨leftOut, rightOut, events, count, leftPath, rightPath, leftResult, rightResult⟩

end Crypto.BlsFp2Sqrt.ARM64
