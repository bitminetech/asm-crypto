import Proofs.BlsFpPow.ARMStandardSeeds

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFpPow.ARM64 (fullStack)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem serial (base : Word) (c : Invocation base) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧
      (readWords out.mem (outputArea c.cpu).base).value = powerValue (fpInput c) c.exponentWords.value ∧
      out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧ out.status = .Running ∧ out.readReg64 .x0 = 0#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)) ∧
      (∀ p, ¬(fullStack c.cpu).Contains p → ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) := by
  obtain ⟨first, early, onePath, one⟩ := seed_one c
  obtain ⟨second, middle, basePath, seeds⟩ := seed_base c one (onePath.keeps_code c.wrapperLoaded) (onePath.keeps_code c.productLoaded)
  have initial := onePath.append basePath
  obtain ⟨third, initEvents, initPath, table⟩ := start_table c seeds (initial.keeps_code c.wrapperLoaded)
  have prepared := initial.append initPath
  obtain ⟨out, last, rest, value, pc, stack, live, status, saved, frame⟩ := complete_from_seeded_table c (fpInput c) table
    (prepared.keeps_code c.wrapperLoaded) (prepared.keeps_code c.productLoaded)
  exact ⟨out, ((early ++ middle) ++ initEvents) ++ last, prepared.append rest, value, pc, stack, live, status, saved, frame⟩

end Crypto.BlsFpPow.ARM64.Standard
