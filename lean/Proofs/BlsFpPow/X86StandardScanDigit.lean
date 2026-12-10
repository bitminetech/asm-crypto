import Proofs.BlsFpPow.X86StandardTableStart
import Proofs.BlsFpPow.X86Exponent

namespace Crypto.BlsFpPow.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpMul (limbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted execute_append)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.BlsFpPow.X86_64 (DigitSite tableAddress word_access examine_branch)
open Crypto.BlsFpPow.X86_64.Standard.StandardCall (read_word_eq)

def Invocation.exponentWords {accelerated : Bool} {base : Val} (c : Invocation accelerated base) : Words :=
  Crypto.BlsFpMul.X86_64.readLimbs c.cpu.mem (exponentArea c.cpu).base

theorem input_exponent_limb {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (i : Fin 6) :
    c.cpu.mem.readSize .q ((exponentArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (limbs c.exponentWords)[i.val]'(by simpa [limbs] using i.isLt) := by
  fin_cases i <;> simp [Invocation.exponentWords, Crypto.BlsFpMul.X86_64.readLimbs, limbs]

theorem exponent_available {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu} (frame : TableFrame c s) (i : Fin 96) :
    s.mem.readSize .q (tableAddress s i.val) = exponentWord c.exponentWords.value (i.val / 16) ∧
      DataPermitted c.authority ⟨false, tableAddress s i.val, 8⟩ := by
  let word : Fin 6 := ⟨i.val / 16, by have := i.isLt; omega⟩
  have fits : 8 * (i.val / 16) + 8 ≤ (exponentArea c.cpu).bytes := by change _ ≤ 48; have := i.isLt; omega
  unfold tableAddress
  rw [frame.exponent]
  refine ⟨?_, word_access _ _ false _ c.exponent.extent fits c.exponent.read⟩
  have fromInput := read_word_eq (frame.external.on c.stackExponent) c.exponent.extent _ fits
  exact fromInput.trans ((input_exponent_limb c word).trans (exponent_from_limbs c.exponentWords word).symm)


set_option maxRecDepth 16000 in
theorem scan_checked (accelerated : Bool) :
    checkedFragment accelerated DigitSite.scan.offset DigitSite.scan.code = true := by
  cases accelerated <;> decide +kernel

theorem scan_replay_exact {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu}
    (frame : TableFrame c s) (i : Fin 96) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (pc : s.rip = base + BitVec.ofNat 64 DigitSite.scan.offset) (code : loaded (instructions accelerated) base s)
    (target : canonical (s.rip + 27#64 + DigitSite.scan.displacement) = true) :
    WrapperReplay accelerated base c.authority s (publicEvents DigitSite.scan.code s) (DigitSite.scan.result s) ∧
      (DigitSite.scan.result s).rip = s.rip + 27#64 + (if DigitSite.scan.taken (digit c.exponentWords.value i.val) then DigitSite.scan.displacement else 0#64) ∧
      (DigitSite.scan.result s).mem = s.mem ∧ (DigitSite.scan.result s).ms = none ∧
      (DigitSite.scan.result s).regs.get .rax = BitVec.ofNat 64 (digit c.exponentWords.value i.val) := by
  obtain ⟨literal, grant⟩ := exponent_available c frame i
  have result := examine_branch DigitSite.scan s c.exponentWords.value i frame.active index literal target
  have effect : execute DigitSite.scan.code s = DigitSite.scan.result s := by
    rw [Crypto.BlsFpPow.X86_64.DigitSite.code, execute_append]
    rfl
  have live : (execute DigitSite.scan.code s).ms = none := effect.symm ▸ result.2.2.1
  have run := replay_fragment_events (scan_checked accelerated) pc code c.wrapperRights
    (DigitSite.scan.grants i frame.active index grant) live
  exact ⟨effect ▸ run, result⟩

end Crypto.BlsFpPow.X86_64.Standard
