import Proofs.BlsFpPow.X86StandardScanDigit
import Proofs.BlsFpPow.X86Scan

namespace Crypto.BlsFpPow.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpPow.X86_64 (DigitSite LatchSite examine examine_branch latch_effect)
open Crypto.BlsFpPow.X86_64.Standard.StandardCall (OutsideFrame)

theorem DigitSite.follow_frame (site : DigitSite) {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu}
    (frame : TableFrame c s) (i : Fin 96) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip + 27#64 + site.displacement) = true) :
    TableFrame c (site.result s) ∧ (site.result s).regs.get .r12 = s.regs.get .r12 := by
  obtain ⟨literal, _⟩ := exponent_available c frame i
  have effect := examine_branch site s c.exponentWords.value i frame.active index literal target
  have kept (reg : GPR) (cr : GPR.rcx ≠ reg) (ar : GPR.rax ≠ reg) :=
    site.keeps s reg cr ar c.exponentWords.value i frame.active index literal target
  refine ⟨⟨(kept .rsp (by decide) (by decide)).trans frame.stack, effect.2.2.1,
    (kept .rbx (by decide) (by decide)).trans frame.output,
    (kept .rbp (by decide) (by decide)).trans frame.exponent, ?_, ?_⟩, kept .r12 (by decide) (by decide)⟩
  · change OutsideFrame c.cpu (step site.branch (execute examine s)).mem
    rw [effect.2.1]
    exact frame.external
  · change SavedIntact c.cpu (step site.branch (execute examine s)).mem
    rw [effect.2.1]
    exact frame.saved

theorem LatchSite.follow_frame (site : LatchSite) {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu} (i : Fin 96)
    (frame : TableFrame c s) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip + 6#64 + site.displacement) = true) :
    TableFrame c (execute site.code s) := by
  have result := latch_effect site s i frame.active index target
  refine ⟨(result.other .rsp (by decide)).trans frame.stack, result.live,
    (result.other .rbx (by decide)).trans frame.output, (result.other .rbp (by decide)).trans frame.exponent, ?_, ?_⟩
  · rw [result.memory]
    exact frame.external
  · rw [result.memory]
    exact frame.saved


set_option maxRecDepth 16000 in
theorem scan_latch_checked (accelerated : Bool) :
    checkedFragment accelerated LatchSite.scan.offset LatchSite.scan.code = true := by
  cases accelerated <;> decide +kernel

end Crypto.BlsFpPow.X86_64.Standard
