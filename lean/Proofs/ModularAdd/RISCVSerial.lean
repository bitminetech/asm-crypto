import Proofs.ModularAdd.RISCVEffects

namespace Crypto.P256.ModAdd.RISCV64

open Crypto.RISCV64 (CPU)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem serial_effect (s : CPU) :
    let a := readLimbs s.mem (s.reg 11#5)
    let b := readLimbs s.mem (s.reg 12#5)
    let m := readLimbs s.mem (s.reg 13#5)
    let out := execute code s
    out.mem = writeLimbs s.mem (s.reg 10#5) (selectLimbs a b m) ∧
      out.pc = s.reg 1#5 &&& 18446744073709551614#64 ∧ out.reg 2#5 = s.reg 2#5 := by
  let a := readLimbs s.mem (s.reg 11#5)
  let b := readLimbs s.mem (s.reg 12#5)
  let m := readLimbs s.mem (s.reg 13#5)
  let sum := addLimbs a b
  let diff := subLimbs sum.1 m
  let summed := execute addCode s
  let subtracted := execute subtractCode summed
  let selected := execute selectCode subtracted
  obtain ⟨sumResult, carry, sumMem, sumPtr, sumMod, sumLink, sumStack⟩ := add_effect s
  obtain ⟨diffResult, borrow, original, diffMem, diffCarry, diffPtr, diffLink, diffStack⟩ :=
    subtract_effect summed
  change accumulated summed = sum.1 at sumResult
  rw [sumResult, sumMem, sumMod] at diffResult borrow
  have first : subtracted.reg 30#5 = flagWord sum.2 := diffCarry.trans carry
  have second : subtracted.reg 31#5 = flagWord diff.2 := borrow
  obtain ⟨result, selectMem, selectPtr, selectLink, selectStack⟩ :=
    select_effect subtracted sum.2 diff.2 first second
  rw [original, sumResult, diffResult] at result
  have final : accumulated selected = selectLimbs a b m := result
  obtain ⟨written, registers, returned⟩ := finish_effect selected
  rw [selectMem, diffMem, sumMem, selectPtr, diffPtr, sumPtr, final] at written
  have finalStack : (execute finishCode selected).reg 2#5 = s.reg 2#5 := by
    unfold Crypto.RISCV64.CPU.reg
    rw [registers]
    exact selectStack.trans (diffStack.trans sumStack)
  simpa only [code, execute, List.foldl_append] using
    (show (execute finishCode selected).mem = writeLimbs s.mem (s.reg 10#5) (selectLimbs a b m) ∧
      (execute finishCode selected).pc = s.reg 1#5 &&& 18446744073709551614#64 ∧ (execute finishCode selected).reg 2#5 = s.reg 2#5 from
      ⟨written, returned.trans (congrArg (fun p : Word => p &&& 18446744073709551614#64) (selectLink.trans (diffLink.trans sumLink))), finalStack⟩)

end Crypto.P256.ModAdd.RISCV64
