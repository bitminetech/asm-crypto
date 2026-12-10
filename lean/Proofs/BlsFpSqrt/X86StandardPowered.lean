import Proofs.BlsFpSqrt.X86StandardPowerRun

namespace Crypto.BlsFpSqrt.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp6Mul (toFp fromFp)
open EthLib.Cryptography.Bls (Fp)

def candidateValue (s : Cpu) := fromFp (Fp.powNat (toFp (inputValue s)) Crypto.BlsFpSqrt.exponent)

structure Powered {fast : Bool} {base : Val} (c : Invocation fast base) (out : Cpu) : Prop where
  pc : out.rip = base + 39#64
  live : out.ms = none
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp - 152#64
  savedInput : out.regs.get .rbp = (inputArea c.cpu).base
  savedOutput : out.regs.get .rbx = (outputArea c.cpu).base
  value : (readLimbs out.mem (candidateArea c.cpu).base).value = candidateValue c.cpu
  saved : ∀ p, (savedArea c.cpu).Contains p → out.mem.read p = (pushedMemory c.cpu 6).read p
  unchanged : ∀ p, ¬(frame c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p

private theorem caller_save {fast : Bool} {base : Val} (c : Invocation fast base) (r : GPR) (away : r ≠ .rsp) :
    (powerEntry c).regs.get r = (entered c.cpu).regs.get r := by
  exact Regs.get_set_ne _ _ _ _ away.symm

set_option maxRecDepth 16000 in
 theorem powered_value {fast : Bool} {base : Val} (c : Invocation fast base) {events : List Event} {out : Cpu}
    (path : Crypto.BlsFpPow.X86_64.Standard.Native fast (powerAt fast base) (powerAuthority c) (powerEntry c) events out)
    (result : Crypto.BlsFpPow.X86_64.Standard.Result (checkedPowerInvocation c) out) : Powered c out := by
  have ready := prepare c.cpu c.active
  refine ⟨result.pc.trans (power_return c), result.live, ?_, ?_, ?_, power_result_value c out result, ?_, ?_⟩
  · have step : out.regs.get .rsp = (powerEntry c).regs.get .rsp + 8#64 := result.stack
    rw [step, (power_registers c).2.2.2.1]
    bv_omega
  · exact (result.saves 1).trans ((caller_save c .rbp (by decide)).trans ready.savedInput)
  · exact (result.saves 0).trans ((caller_save c .rbx (by decide)).trans ready.savedOutput)
  · intro p inside
    have outside : ¬(powerScope c).exclusive p := by
      rintro (scratch | output)
      · rw [power_frame c] at scratch
        exact regionSlices_disjoint (frame c.cpu) 0 936 1048 48 c.frame_valid
          (by decide) (by change 1048 + 48 ≤ 1096; decide) p ⟨scratch, inside⟩
      · rw [power_output c] at output
        exact regionSlices_disjoint (frame c.cpu) 944 48 1048 48 c.frame_valid
          (by decide) (by change 1048 + 48 ≤ 1096; decide) p ⟨output, inside⟩
    exact (path.keeps_unwritable p (fun w => outside w.2)).trans (power_keeps_saved c p inside)
  · intro p outside
    exact (path.keeps_unwritable p (fun w => outside (child_write_in_frame c p w.2))).trans
      (power_keeps_outside c p outside)

theorem power_serial {fast : Bool} {base : Val} (c : Invocation fast base) :
    ∃ out events, Crypto.BlsFpPow.X86_64.Standard.Native fast (powerAt fast base) (powerAuthority c)
      (powerEntry c) events out ∧ Powered c out := by
  obtain ⟨out, events, path, result⟩ := actual_power c
  exact ⟨out, events, path, powered_value c path result⟩
end Crypto.BlsFpSqrt.X86_64.Standard
