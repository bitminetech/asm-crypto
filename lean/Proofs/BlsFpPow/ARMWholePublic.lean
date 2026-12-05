import Proofs.BlsFpPow.ARMTableSeedsPublic
import Proofs.BlsFpPow.ARMScanEntryPublic
import Proofs.BlsFpPow.ARMFirstPublic
import Proofs.BlsFpPow.ARMZeroPublic
import Proofs.BlsFpPow.ARMOutputPublic
import Proofs.BlsFpPow.ARMScheduledValue

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFpNeg.ARM64 (readWords)

structure SamePublic {base : Word} (c d : Invocation base) : Prop where
  entry : SharedEntry c d
  input : (inputArea c.cpu).base = (inputArea d.cpu).base
  output : (outputArea c.cpu).base = (outputArea d.cpu).base
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr

private theorem scan_accumulator_paired {base : Word} {c d : Invocation base} {s t : State}
    (a : Scanned c s) (b : Scanned d t) (same : SamePublic c d)
    (wrapS : (imageAt base .wrapper).CodeLoaded s.mem) (wrapT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem) :
    ∃ outS outT events, events.length ≤ 219470 ∧
      LinkedExecution (imageAt base) s events outS ∧ LinkedExecution (imageAt base) t events outT ∧
      Accumulator c outS c.exponentWords.value ∧ Accumulator d outT d.exponentWords.value ∧
      outS.pc = base + 404#64 ∧ outT.pc = base + 404#64 := by
  let e := c.exponentWords.value
  have fits : e < 16 ^ 96 := exponent_value_fits c.exponentWords
  by_cases zero : rounds e 96 = 0
  · obtain ⟨_, scanS⟩ := a.scan
    obtain ⟨_, scanT⟩ := b.scan
    have zeroS : rounds c.exponentWords.value 96 = 0 := zero
    have zeroT : rounds d.exponentWords.value 96 = 0 := by rw [← same.entry.exponent]; exact zero
    have siteS : s.pc = base + 184#64 := by simpa only [zeroS, if_true] using scanS.pc
    have siteT : t.pc = base + 184#64 := by simpa only [zeroT, if_true] using scanT.pc
    obtain ⟨events, count, oneS, oneT⟩ := zero_paired a b siteS siteT wrapS wrapT same.entry.stack
    obtain ⟨_, _, valueS, pcS⟩ := zero_accumulator_exact c a siteS wrapS
    obtain ⟨_, _, valueT, pcT⟩ := zero_accumulator_exact d b siteT wrapT
    have low := scanned_digits e fits
    rw [zero] at low
    have zeroValue : 0 = c.exponentWords.value := low
    have other := zeroValue.trans same.entry.exponent
    exact ⟨_, _, events, by omega, oneS, oneT, zeroValue ▸ valueS, other ▸ valueT, pcS, pcT⟩
  · obtain ⟨u, v, first, firstCount, initS, initT, currentS, currentT⟩ :=
      initial_accumulator_paired a b same.entry.exponent zero wrapS wrapT same.entry.stack
    have limit : rounds e 96 - 1 ≤ 96 := by have := rounds_le e 96; omega
    obtain ⟨outS, outT, last, roundCount, tailS, tailT, doneS, doneT⟩ := rounds_paired (rounds e 96 - 1)
      (digit e (rounds e 96 - 1)) limit currentS currentT (initS.keeps_code wrapS) (initT.keeps_code wrapT)
      (initS.keeps_code mulS) (initT.keeps_code mulT) same.entry
    have folded := fold_initial_digit e zero fits
    have resultS : Accumulator c outS c.exponentWords.value :=
      Eq.mp (congrArg (Accumulator c outS) folded) doneS.accum
    have resultT : Accumulator d outT d.exponentWords.value :=
      Eq.mp (congrArg (Accumulator d outT) (folded.trans same.entry.exponent)) doneT.accum
    refine ⟨outS, outT, first ++ last, ?_, initS.append tailS, initT.append tailT, resultS, resultT,
      by simpa using doneS.pc, by simpa using doneT.pc⟩
    rw [List.length_append, firstCount]
    omega

private theorem complete_result {base : Word} {c : Invocation base} {s out : State}
    (accum : Accumulator c s c.exponentWords.value) (result : OutputResult c s out) : SerialResult c out :=
  ⟨(congrArg Crypto.BlsFpNeg.Words.value result.value).trans accum.value, result.pc, result.stack, result.live,
    result.saved, result.memory⟩

def instructionBound : Nat := 230000

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7500000 in
theorem whole_paired {base : Word} {c d : Invocation base} (same : SamePublic c d) :
    ∃ outS outT events, events.length ≤ instructionBound ∧ LinkedExecution (imageAt base) c.cpu events outS ∧
      LinkedExecution (imageAt base) d.cpu events outT ∧ SerialResult c outS ∧ SerialResult d outT := by
  obtain ⟨start, startCount, beginS, beginT⟩ := tables_begin_paired (⟨same.entry.stack, same.input⟩ : SeedPublic c d)
  obtain ⟨_, _, seedsS⟩ := begin_precompute_exact c
  obtain ⟨_, _, seedsT⟩ := begin_precompute_exact d
  obtain ⟨tableS, tableT, table, tableCount, loopS, loopT, readyS, readyT⟩ := table_loop_paired 14 (by decide) seedsS seedsT
    (beginS.keeps_code c.wrapperLoaded) (beginT.keeps_code d.wrapperLoaded)
    (beginS.keeps_code c.productLoaded) (beginT.keeps_code d.productLoaded) same.entry.stack
  have builtS := beginS.append loopS
  have builtT := beginT.append loopT
  obtain ⟨_, _, scan, scanCount, scanS, scanT, foundS, foundT⟩ := scan_entry_paired readyS readyT
    (builtS.keeps_code c.wrapperLoaded) (builtT.keeps_code d.wrapperLoaded) same.entry
  have scannedS := builtS.append scanS
  have scannedT := builtT.append scanT
  obtain ⟨_, _, window, windowCount, windowS, windowT, accS, accT, pcS, pcT⟩ := scan_accumulator_paired foundS foundT same
    (scannedS.keeps_code c.wrapperLoaded) (scannedT.keeps_code d.wrapperLoaded)
    (scannedS.keeps_code c.productLoaded) (scannedT.keeps_code d.productLoaded)
  have calculatedS := scannedS.append windowS
  have calculatedT := scannedT.append windowT
  obtain ⟨finish, finishCount, finishS, finishT⟩ := output_paired accS.frame accT.frame pcS pcT (calculatedS.keeps_code c.wrapperLoaded)
    (calculatedT.keeps_code d.wrapperLoaded) same.entry.stack same.output same.link
  obtain ⟨_, _, resultS⟩ := write_output_exact c accS.frame pcS (calculatedS.keeps_code c.wrapperLoaded)
  obtain ⟨_, _, resultT⟩ := write_output_exact d accT.frame pcT (calculatedT.keeps_code d.wrapperLoaded)
  refine ⟨_, _, (((start ++ table) ++ scan) ++ window) ++ finish, ?_, calculatedS.append finishS, calculatedT.append finishT,
    complete_result accS resultS, complete_result accT resultT⟩
  simp only [List.length_append, startCount, tableCount, finishCount, instructionBound]
  omega

theorem scheduled_trace_paired {base : Word} {c d : Invocation base} (same : SamePublic c d)
    (envS : c.Environment) (envT : d.Environment) :
    ∃ outS outT events, LinkedSchedule (imageAt base) envS 0 c.cpu events outS ∧
      LinkedSchedule (imageAt base) envT 0 d.cpu events outT := by
  obtain ⟨_, _, events, _, walkS, walkT, _, _⟩ := whole_paired same
  obtain ⟨outS, scheduleS, _, _⟩ := walkS.scheduled envS c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  obtain ⟨outT, scheduleT, _, _⟩ := walkT.scheduled envT d.permissions 0 d.cpu rfl (fun _ _ => rfl)
  exact ⟨outS, outT, events, scheduleS, scheduleT⟩

end Crypto.BlsFpPow.ARM64
