import Proofs.BlsFpSqrt.RISCVStandardPowerView
import Proofs.BlsFpInverse.RISCVStandardPowerCall
import Proofs.BlsFpInverse.RISCVStandardPrelude
import Proofs.BlsFpPow.RISCVStandardPlatform

namespace Crypto.BlsFpInverse.RISCV64.Standard

open Crypto.BlsFpInverse.Standard

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul (fromFp toFp)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_pc view_register)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_power)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

def inverseValue (s : CPU) : Nat := fromFp (toFp (inputValue s)).inverse

structure Powered {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  pc : out.pc = base + 50#64
  stack : out.reg 2#5 = c.cpu.reg 2#5 - 112#64
  value : (readLimbs out.mem (outputArea c.cpu).base).value = inverseValue c.cpu
  permission : ∀ p, out.mem.perm p = c.cpu.mem.perm p
  saved : ∀ p, (savedArea c.cpu).Contains p → out.mem.cells p = (powerEntry c.cpu).mem.cells p
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

theorem exponent_value {base : Addr} (c : Invocation base) :
    (powerInvocation c).exponentWords.value = Fp.modulus - 2 := by
  unfold Crypto.BlsFpPow.RISCV64.Standard.Invocation.exponentWords
  change (readLimbs (narrowedEntry base c.cpu).mem
    (Crypto.BlsFpPow.RISCV64.Standard.exponentArea (powerEntry c.cpu)).base).value = _
  rw [power_exponent c]
  have apart : (frame c.cpu).Disjoint (exponentArea base) :=
    fun p h => c.separated p (.inr h.1) (.inr (.inr (.inr (.inr (.inr (.inl h.2))))))
  rw [narrowed_field c _ c.literal.extent (by change 48 ≤ 48; decide) apart]
  exact c.exponentMatch

private theorem input_child {base : Addr} (c : Invocation base) :
    Crypto.BlsFpPow.RISCV64.Standard.inputFp (powerInvocation c) = toFp (inputValue c.cpu) := by
  unfold Crypto.BlsFpPow.RISCV64.Standard.inputFp
  change toFp (readLimbs (narrowedEntry base c.cpu).mem
    (Crypto.BlsFpPow.RISCV64.Standard.inputArea (powerEntry c.cpu)).base).value = _
  rw [power_input c.cpu, narrowed_field c _ c.input.extent (by change 48 ≤ 48; decide) c.stackInput]
  rfl

private theorem no_saved_write {base : Addr} (c : Invocation base) (p : Addr)
    (inside : (savedArea c.cpu).Contains p) : ¬(powerScope base c.cpu).exclusive p := by
  rintro (output | stack)
  · rw [power_output c.cpu] at output
    exact c.stackOutput p ⟨saved_inside c p inside, output⟩
  · rw [power_frame] at stack
    exact regionSlices_disjoint (frame c.cpu) 0 1008 1008 104 c.frame_valid
      (by decide) (by change 1008 + 104 ≤ 1120; decide) p ⟨stack, inside⟩

theorem restore_power_result {base : Addr} (c : Invocation base) {s : CPU} {events : List (List Access)}
    (path : Crypto.BlsFpPow.RISCV64.Standard.Native (powAt base) (narrowedEntry base c.cpu) events s)
    (value : Crypto.BlsFpPow.RISCV64.Standard.SerialResult (powerInvocation c) s) :
    ∃ out, Crypto.BlsFpPow.RISCV64.Standard.Native (powAt base) (powerEntry c.cpu) events out ∧ Powered c out := by
  obtain ⟨out, native, same, remains⟩ := restore_power path (powerEntry c.cpu) rfl
  have arithmetic := value.output
  unfold Crypto.BlsFpPow.RISCV64.Standard.tableValue at arithmetic
  rw [input_child, exponent_value, pow_eq_inverse] at arithmetic
  change (readLimbs s.mem (Crypto.BlsFpPow.RISCV64.Standard.outputArea (powerEntry c.cpu)).base).value = _ at arithmetic
  rw [same, power_output c.cpu, view_mem] at arithmetic
  simp only [readLimbs, Crypto.BlsFpSqrt.ARM64.Restricted.restricted_read64] at arithmetic
  have pc := value.pc
  have sp := value.stack
  rw [same, view_pc] at pc
  rw [same, view_register] at sp
  refine ⟨out, native, ⟨pc.trans (power_link c), sp.trans (power_stack c.cpu), arithmetic,
    fun p => (native.perm p).trans (prelude_permissions c.cpu p),
    fun p held => remains p (no_saved_write c p held), ?_⟩⟩
  intro p stack output
  exact (remains p (fun owns => (exclusive_inside c p owns).elim output stack)).trans (prelude_bytes c p stack)

structure SamePublic {base : Addr} (c d : Invocation base) : Prop where
  stack : c.cpu.reg 2#5 = d.cpu.reg 2#5
  input : (inputArea c.cpu).base = (inputArea d.cpu).base
  output : (outputArea c.cpu).base = (outputArea d.cpu).base
  link : c.cpu.reg 1#5 = d.cpu.reg 1#5

theorem child_public {base : Addr} {c d : Invocation base} (same : SamePublic c d) :
    Crypto.BlsFpPow.RISCV64.Standard.SamePublic (powerInvocation c) (powerInvocation d) := by
  refine ⟨?_, ?_, ?_, ?_, (exponent_value c).trans (exponent_value d).symm, ?_⟩
  · change (powerEntry c.cpu).reg 2#5 = (powerEntry d.cpu).reg 2#5
    rw [power_stack, power_stack, same.stack]
  · exact (congrArg Region.base (power_input c.cpu)).trans
      (same.input.trans (congrArg Region.base (power_input d.cpu)).symm)
  · exact (congrArg Region.base (power_output c.cpu)).trans
      (same.output.trans (congrArg Region.base (power_output d.cpu)).symm)
  · exact congrArg Region.base ((power_exponent c).trans (power_exponent d).symm)
  · change (powerEntry c.cpu).reg 1#5 = (powerEntry d.cpu).reg 1#5
    rw [power_link c, power_link d]

end Crypto.BlsFpInverse.RISCV64.Standard
