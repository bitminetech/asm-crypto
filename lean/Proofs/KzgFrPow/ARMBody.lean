import Proofs.KzgFrPow.ARMLoop
import Proofs.KzgFrPow.ARMScanned

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrInverse (oneWords bitsFromHigh updatePower)
open Crypto.Kzg.FrSub (modulus)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

def bodyEnd (s : State) : State :=
  if significant s = 0 then scanned s else runRounds (exponentAt s) (significant s - 1) (scanned s)

structure WholeBody {base : Word} (c : Invocation base) where
  path : ∃ observations, LinkedExecution (imageAt base) c.cpu observations (bodyEnd c.cpu)
  state : RoundState base (exponentAt c.cpu) (bodyEnd c.cpu)
  pc : (bodyEnd c.cpu).pc = base + 0xc8#64
  sp : (bodyEnd c.cpu).sp = powerLocals c.cpu
  dest : (bodyEnd c.cpu).readReg64 .x19 = c.cpu.readReg64 .x2
  value : acc (bodyEnd c.cpu) = (bitsFromHigh (exponentAt c.cpu).value (significant c.cpu)).foldl
    (updatePower (readLimbs c.cpu.mem (baseRegion c.cpu).base).value) oneWords.value
  frame : ∀ a, ¬(activeScratch (scanned c.cpu)).Contains a →
    (bodyEnd c.cpu).mem.cells a = (initialized c.cpu).mem.cells a

theorem Invocation.body {base : Word} (c : Invocation base) : Nonempty (WholeBody c) := by
  obtain ⟨s⟩ := c.scanResult
  have accValue : acc (scanned c.cpu) = oneWords.value := congrArg Crypto.P256.ModAdd.Words.value s.accumulator
  have baseValue : original (scanned c.cpu) = (readLimbs c.cpu.mem (baseRegion c.cpu).base).value :=
    congrArg Crypto.P256.ModAdd.Words.value s.input
  by_cases zero : significant c.cpu = 0
  · have onlyScan : bodyEnd c.cpu = scanned c.cpu := if_pos zero
    refine ⟨⟨onlyScan.symm ▸ s.assignments, onlyScan.symm ▸ s.state, ?_, onlyScan.symm ▸ s.stack,
      onlyScan.symm ▸ s.destination, ?_, fun a _ => ?_⟩⟩
    · rw [onlyScan, s.site, if_pos zero]
    · rw [onlyScan, zero, bitsFromHigh, List.foldl_nil]
      exact accValue
    · rw [onlyScan, s.memory]
  · have bounded : significant c.cpu ≤ 256 := rounds_le _ _
    have range : significant c.cpu - 1 < 256 := by omega
    have start : (scanned c.cpu).pc = base + 0x7c#64 := by simpa only [if_neg zero] using s.site
    have index := s.counter (Nat.pos_of_ne_zero zero)
    have canonical : acc (scanned c.cpu) < modulus := accValue.symm ▸ (by decide +kernel)
    have baseCanonical : original (scanned c.cpu) < modulus := baseValue.symm ▸ c.canonical
    have loop := run_rounds (scanned c.cpu) (significant c.cpu - 1) range s.state start index canonical baseCanonical
    have afterLoop : bodyEnd c.cpu = runRounds (exponentAt c.cpu) (significant c.cpu - 1) (scanned c.cpu) := if_neg zero
    obtain ⟨before, initial⟩ := s.assignments
    obtain ⟨after, roundsPath, _⟩ := loop.path
    refine ⟨⟨⟨before ++ after, afterLoop.symm ▸ initial.append roundsPath⟩, afterLoop.symm ▸ loop.state,
      afterLoop.symm ▸ loop.site, afterLoop.symm ▸ loop.sp.trans s.stack, afterLoop.symm ▸ loop.dest.trans s.destination,
      ?_, fun a apart => ?_⟩⟩
    · rw [afterLoop, loop.value, baseValue, accValue, Nat.sub_add_cancel (Nat.pos_of_ne_zero zero)]
    · rw [afterLoop, loop.frame a apart, s.memory]

end Crypto.Kzg.FrPow.ARM64
