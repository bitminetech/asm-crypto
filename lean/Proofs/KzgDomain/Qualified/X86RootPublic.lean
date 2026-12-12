import Proofs.KzgRootsOfUnity.Qualified.X86Paired

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Kzg.FrPow.X86_64 (status_effect status_facts statusZero cleared)
open Crypto.Kzg.FrPow (ExponentWords)

private theorem domain_finish_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : publicEvents exit s = publicEvents exit t := by
  rw [publicEvents_regular (by decide), publicEvents_regular (by decide)]
  have fs := status_facts s ls
  have ft := status_facts t lt
  have nextPC : (cleared s).rip = (cleared t).rip := by
    rw [status_effect _ ls, status_effect _ lt]
    change s.rip + 2#64 = t.rip + 2#64
    rw [pc]
  have sameSP := fs.2.1.trans (sp.trans ft.2.1.symm)
  have tail := Crypto.Kzg.FrPow.X86_64.return_public 72#64 fs.1 ft.1 nextPC sameSP
  change (s.rip, statusZero, []) :: Crypto.X25519.Mul.X86_64.publicEvents (returnCode 72#64 4) (cleared s) =
    (t.rip, statusZero, []) :: Crypto.X25519.Mul.X86_64.publicEvents (returnCode 72#64 4) (cleared t)
  rw [pc, tail]

theorem domain_paired_replay {base : Val} {s t : Cpu} {order : Nat}
    (a : ScopedInvocation base s order) (b : ScopedInvocation base t order)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (input : s.regs.get .rdi = t.regs.get .rdi)
    (dest : s.regs.get .rsi = t.regs.get .rsi) :
    ∃ u v events, LinkedReplay base a.authority s events u ∧ LinkedReplay base b.authority t events v ∧
      Returned a u ∧ Returned b v := by
  obtain ⟨k, lo, hi, rfl⟩ := a.validOrder
  have two : 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have fits : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  obtain ⟨_, prepA⟩ := prepare_exponent a lo hi
  obtain ⟨_, prepB⟩ := prepare_exponent b lo hi
  have prepStepB := prepB.canonicalTrace
  rw [← preparation_public a b lo hi stack input] at prepStepB
  obtain ⟨_, convertedA⟩ := run_generator a prepA
  obtain ⟨_, convertedB⟩ := run_generator b prepB
  obtain ⟨_, convA, convB⟩ := conversion_paired prepA prepB convertedA convertedB stack dest
  obtain ⟨_, argsA, linkA, tableA, sizeA, wordsA, childMemA, ⟨_, budgetA, pathA⟩, edgeA⟩ :=
    enter_power a prepA convertedA
  obtain ⟨_, argsB, linkB, tableB, sizeB, wordsB, childMemB, ⟨_, budgetB, pathB⟩, edgeB⟩ :=
    enter_power b prepB convertedB
  have localSP : locals s = locals t := congrArg (· - 120#64) stack
  rw [← power_edge_public (convertedA.pc.trans convertedB.pc.symm)
    (convertedA.sp.trans (localSP.trans convertedB.sp.symm)) convertedA.live convertedB.live] at edgeB
  have roots := power_events_public a b pathA pathB argsA argsB linkA linkB wordsA wordsB stack dest
  obtain ⟨_, valueA⟩ := run_power a pathA argsA linkA tableA sizeA wordsA
  obtain ⟨_, valueB⟩ := run_power b pathB argsB linkB tableB sizeB wordsB
  have powA := valueA.canonicalTrace
  have powB := valueB.canonicalTrace
  obtain ⟨_, pA, runA⟩ := valueA.trace
  obtain ⟨_, pB, runB⟩ := valueB.trace
  obtain ⟨_, firstA, visitA⟩ := first_value_segment a (by rw [List.length_append]; omega) (pathA.append runA) valueA two
  obtain ⟨_, firstB, visitB⟩ := first_value_segment b (by rw [List.length_append]; omega) (pathB.append runB) valueB two
  rw [← roots] at powB
  have table := valueA.table.trans (dest.trans valueB.table.symm)
  rw [← first_events_public valueA.pc valueB.pc valueA.live valueB.live table] at visitB
  have initialA := firstA.loop_start (first_saved a two prepA convertedA valueA firstA childMemA)
  have initialB := firstB.loop_start (first_saved b two prepB convertedB valueB firstB childMemB)
  obtain ⟨_, _, _, loopA, loopB, endA, endB⟩ :=
    paired_loop initialA initialB stack dest (by decide) (by omega) fits
  obtain ⟨_, factsA, retA⟩ := finish_segment a endA
  obtain ⟨_, factsB, retB⟩ := finish_segment b endB
  rw [← domain_finish_public (endA.pc.trans endB.pc.symm)
    (endA.stack.trans (localSP.trans endB.stack.symm)) endA.live endB.live] at retB
  exact ⟨_, _, _, (((((prepA.canonicalTrace.append convA).append edgeA).append powA).append visitA).append loopA).append retA,
    (((((prepStepB.append convB).append edgeB).append powB).append visitB).append loopB).append retB, factsA, factsB⟩

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
