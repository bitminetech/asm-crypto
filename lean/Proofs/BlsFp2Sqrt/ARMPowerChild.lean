import Proofs.BlsFp2Sqrt.ARMPower
import Proofs.BlsFpPow.ARMStandardScheduledValue
import Proofs.BlsFpPow.ARMStandardABI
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
  value : fieldValue out.mem (entry.readReg64 .x2) =
    fromFp (Fp.powNat (toFp (fieldValue entry.mem (entry.readReg64 .x0))) exponent)
  returns : out.pc = entry.readReg64 .lr
  stack : out.sp = entry.sp
  input : out.readReg64 .x20 = entry.readReg64 .x20
  output : out.readReg64 .x19 = entry.readReg64 .x19
  live : out.status = .Running
  kept : Kept entry out
  frame : ∀ p, ¬(BlsFpPow.ARM64.fullStack entry).Contains p →
    ¬(BlsFpPow.ARM64.Standard.outputArea entry).Contains p → out.mem.cells p = entry.mem.cells p

private theorem read_view (sc : BorrowScope) (s : State) (p : Address) :
    readWords (BlsFp12Mul.ARM64.view sc s).mem p = readWords s.mem p := by
  simp only [view_mem, readWords, BlsFp6Mul.RISCV64.restricted_read64]

theorem realize_power {base : Address} {entry child : State} {events : List InstructionObservation}
    (call : BlsFpPow.ARM64.Standard.Invocation (powerAt base))
    (readable : call.cpu = powerView base entry)
    (walk : LinkedExecution (BlsFpPow.ARM64.Standard.imageAt (powerAt base)) call.cpu events child)
    (result : BlsFpPow.ARM64.Standard.FunctionalResult call child) :
    ∃ out, LinkedExecution (imageAt base) entry events out ∧ PowerResult entry out call.exponentWords.value := by
  let scope := BlsFpPow.ARM64.Standard.scope (powerAt base) entry
  obtain ⟨out, path, viewed, outside⟩ := restore_linked_path (scope := scope) walk entry readable
  have returned := result.returns
  rw [viewed, readable, powerView, view_pc, view_reg] at returned
  have stack := result.abi.stack
  rw [viewed, readable, powerView, view_sp, view_sp] at stack
  have kept := kept_of_abi result.abi
  have x19 := result.abi.x18_to_x30 19 (by decide)
  have x20 := result.abi.x18_to_x30 20 (by decide)
  rw [viewed, readable, powerView, view_reg, view_reg] at x19 x20
  have value := congrArg EthLib.Base.ByteOrder.ofLE result.value
  rw [BlsFpPow.ARM64.Standard.resultBytes, BlsFpPow.ARM64.Standard.decode_encoded,
    BlsFpPow.reference, BlsFpPow.exponentValue, BlsFpPow.ARM64.Standard.inputBytes,
    BlsFpPow.ARM64.Standard.exponentBytes, BlsFpPow.ARM64.Standard.decode_encoded,
    BlsFpPow.ARM64.Standard.decode_encoded, EthLib.Base.ByteOrder.ofLE_toLE,
    Nat.mod_eq_of_lt (show fromFp (_ : Fp) < 256 ^ 48 from lt_trans
      (show fromFp (_ : Fp) < Fp.modulus from (show Fp from _).lt) (by decide)),
    viewed, readable, power_output, power_input, read_view, power_read_words] at value
  have awake := result.active
  rw [viewed, view_live] at awake
  rw [viewed, readable] at kept
  have keptActual : Kept entry out := by
    refine ⟨?_, kept.vectors, kept.fpsr, kept.threadPointer⟩
    intro r chosen
    simpa only [powerView, view_reg] using kept.regs r chosen
  exact ⟨out, embed_power path, ⟨value, returned, stack, x20, x19, awake,
    keptActual, fun p stack output => outside p (fun h => h.elim output stack)⟩⟩

theorem power_pair {base : Address} {s t : State}
    {c d : BlsFpPow.ARM64.Standard.Invocation (powerAt base)}
    (left : c.cpu = powerView base s) (right : d.cpu = powerView base t)
    (shared : BlsFpPow.ARM64.Standard.SamePublic c d) :
    ∃ s' t' events, events.length ≤ BlsFpPow.ARM64.Standard.instructionBound ∧
      LinkedExecution (imageAt base) s events s' ∧ LinkedExecution (imageAt base) t events t' ∧
      PowerResult s s' c.exponentWords.value ∧ PowerResult t t' d.exponentWords.value := by
  obtain ⟨_, _, events, count, ps, pt, rs, rt⟩ := BlsFpPow.ARM64.Standard.whole_paired c d
    ⟨shared.stack, shared.input⟩ shared.exponentPointer shared.output shared.exponent shared.link
  obtain ⟨leftOut, leftPath, leftResult⟩ := realize_power c left ps rs
  obtain ⟨rightOut, rightPath, rightResult⟩ := realize_power d right pt rt
  exact ⟨leftOut, rightOut, events, count, leftPath, rightPath, leftResult, rightResult⟩

end Crypto.BlsFp2Sqrt.ARM64
