import Proofs.BlsFpPow.ARMStandardInitialize

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpPow.ARM64 (fold_initial_digit)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem nonzero_from_scan {base : Word} (c : Invocation base) {s : State} (a : Fp)
    (work : WorkingMemory c s) (live : s.status = .Running) (pc : s.pc = base + 152#64)
    (index : s.readReg64 .x21 = 95#64)
    (destination : s.readReg64 .x19 = (outputArea c.cpu).base)
    (address : s.readReg64 .x20 = (exponentArea c.cpu).base)
    (table : ∀ j : Fin 16,
      (readWords s.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem)
    (nonzero : rounds c.exponentWords.value 96 ≠ 0) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ RoundEntry c out a 0 c.exponentWords.value := by
  let e := c.exponentWords.value
  let below := rounds e 96 - 1
  have extent : below ≤ 96 := by have h := rounds_le e 96; unfold below; omega
  obtain ⟨mid, early, first, entry⟩ := initialize_nonzero c a work live pc index destination address table wrapper product nonzero
  obtain ⟨out, late, loop, finished⟩ := run_rounds c mid a below (digit e below) extent entry
    (first.keeps_code wrapper) (first.keeps_code product)
  have fits : e < 16 ^ 96 := exponent_value_fits c.exponentWords
  have folded := fold_initial_digit e nonzero fits
  rw [folded] at finished
  exact ⟨out, early ++ late, first.append loop, finished⟩

end Crypto.BlsFpPow.ARM64.Standard
