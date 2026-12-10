import Proofs.BlsFpSqrt.RISCVStandardPowerCall
import Proofs.BlsFpPow.RISCVStandardEqual

namespace Crypto.BlsFpSqrt.RISCV64.Standard

open Crypto.RISCV64 (Addr Access CPU Reg memoryEvent)
open Crypto.Poly1305.RISCV64 (Replay)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul (fromFp toFp)
open Crypto.BlsFpSqrt.ARM64.Restricted (view)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_pc view_register view_mem)
open EthLib.Cryptography.Bls (Fp)

def candidateValue (s : CPU) : Nat := fromFp (Fp.powNat (toFp (inputValue s)) exponent)

structure Powered {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  pc : out.pc = base + 48#64
  stack : out.reg 2#5 = c.cpu.reg 2#5 - 208#64
  output : out.reg 9#5 = (outputArea c.cpu).base
  input : out.reg 18#5 = (inputArea c.cpu).base
  value : (readLimbs out.mem (candidateArea c.cpu).base).value = candidateValue c.cpu
  permission : ∀ p, out.mem.perm p = c.cpu.mem.perm p
  read : ∀ p n, c.cpu.mem.canRead p n = true → out.mem.canRead p n = true
  saved : ∀ p, (savedArea c.cpu).Contains p → out.mem.cells p = (powerEntry base c.cpu).mem.cells p
  frame : ∀ p, ¬(frame c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

theorem exponent_value {base : Addr} (c : Invocation base) {events : List (List Access)}
    (call : Replay Crypto.BlsFpSqrt.Standard.riscvInstructions base c.cpu (entry ++ [call 0]) events (powerEntry base c.cpu)) :
    (powerInvocation c call).exponentWords.value = exponent := by
  unfold Crypto.BlsFpPow.RISCV64.Standard.Invocation.exponentWords
  change (readLimbs (narrowedEntry base c.cpu).mem
    (Crypto.BlsFpPow.RISCV64.Standard.exponentArea (powerEntry base c.cpu)).base).value = _
  rw [power_exponent c]
  have apart : (frame c.cpu).Disjoint (exponentArea base) :=
    fun p h => c.separated p (.inr h.1) (.inr (.inr (.inl h.2)))
  rw [narrowed_field c _ c.literal.extent (by change 48 ≤ 48; decide) apart]
  exact c.exponentMatch

private theorem inputValue_child {base : Addr} (c : Invocation base) {events : List (List Access)}
    (call : Replay Crypto.BlsFpSqrt.Standard.riscvInstructions base c.cpu (entry ++ [call 0]) events (powerEntry base c.cpu)) :
    Crypto.BlsFpPow.RISCV64.Standard.inputFp (powerInvocation c call) = toFp (inputValue c.cpu) := by
  unfold Crypto.BlsFpPow.RISCV64.Standard.inputFp
  change toFp (readLimbs (narrowedEntry base c.cpu).mem
    (Crypto.BlsFpPow.RISCV64.Standard.inputArea (powerEntry base c.cpu)).base).value = _
  rw [power_input c, narrowed_field c _ c.input.extent (by change 48 ≤ 48; decide) c.stackInput]
  rfl

private theorem call_reg (base : Addr) (s : CPU) (r : Reg) (neq : r ≠ 1#5) (nonzero : r ≠ 0#5) :
    (entryState base 0 s).reg r = s.reg r := by
  have project (q : CPU) (pc : Addr) : ({ q with pc := pc } : CPU).reg r = q.reg r := rfl
  have nz : r ≠ 0 := nonzero
  rw [entryState, project, Crypto.RISCV64.reg_put, if_neg nz, if_neg neq]

theorem poly_read {base : Addr} {bytes : List (Array UInt8)} {s t : CPU} {ops : List Crypto.Poly1305.RISCV64.Op}
    {events : List (List Access)} (walk : Replay bytes base s ops events t) (p : Addr) (n : Nat)
    (grant : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction walk with
  | nil => exact grant
  | @step s _ op _ _ _ _ _ ih => exact ih ((op.memory_grants s p n).2 grant)

private theorem power_read {base : Addr} {s t : CPU} {events : List (List Access)}
    (walk : Crypto.BlsFpPow.RISCV64.Standard.Native base s events t) (p : Addr) (n : Nat)
    (grant : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction walk with
  | done => exact grant
  | wrapper head tail ih => exact ih (head.keeps_read p n grant)
  | product code place head tail ih => exact ih (poly_read head p n grant)

private theorem no_saved_write {base : Addr} (c : Invocation base) (p : Addr)
    (inside : (savedArea c.cpu).Contains p) :
    ¬(Crypto.BlsFpPow.RISCV64.Standard.scope (calleeBase base 0) (powerEntry base c.cpu)).exclusive p := by
  rintro (out | stack)
  · rw [power_output c] at out
    exact regionSlices_disjoint (frame c.cpu) 1008 48 1104 104 c.frame_valid
      (by decide) (by change 1104 + 104 ≤ 1216; decide) p ⟨out, inside⟩
  · rw [power_frame c] at stack
    exact regionSlices_disjoint (frame c.cpu) 0 1008 1104 104 c.frame_valid
      (by decide) (by change 1104 + 104 ≤ 1216; decide) p ⟨stack, inside⟩

set_option maxRecDepth 14000 in
theorem restored_balance {base : Addr} (c : Invocation base) {front events : List (List Access)}
    (setup : Replay Crypto.BlsFpSqrt.Standard.riscvInstructions base c.cpu (entry ++ [call 0]) front (powerEntry base c.cpu))
    {s : CPU} (path : Crypto.BlsFpPow.RISCV64.Standard.Native (calleeBase base 0) (narrowedEntry base c.cpu) events s)
    (value : Crypto.BlsFpPow.RISCV64.Standard.SerialResult (powerInvocation c setup) s) :
    ∃ actual, Crypto.BlsFpPow.RISCV64.Standard.Native (calleeBase base 0) (powerEntry base c.cpu) events actual ∧
      Powered c actual ∧ ∀ e ∈ events, ∀ a ∈ e, ∀ p, (outputArea c.cpu).Contains p → ¬(memoryEvent a).writes p := by
  obtain ⟨actual, restored, same, remains⟩ := restore_power path (powerEntry base c.cpu) rfl
  have arithmetic := value.output
  unfold Crypto.BlsFpPow.RISCV64.Standard.tableValue at arithmetic
  rw [inputValue_child, exponent_value] at arithmetic
  change (readLimbs s.mem (Crypto.BlsFpPow.RISCV64.Standard.outputArea (powerEntry base c.cpu)).base).value = _ at arithmetic
  rw [same, power_output c, view_mem, keeps_values] at arithmetic
  have ready := prepare c.cpu
  have returns : actual.pc = base + 48#64 := by
    have final := value.pc
    rw [same, view_pc] at final
    exact final.trans (power_link c)
  have stack : actual.reg 2#5 = c.cpu.reg 2#5 - 208#64 := by
    have final := value.stack
    rw [same, view_register] at final
    exact final.trans (power_stack c)
  refine ⟨actual, restored, ⟨returns, stack, ?_, ?_, arithmetic, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have restore : s.reg 9#5 = (powerEntry base c.cpu).reg 9#5 := value.saved 2
    rw [same, view_register] at restore
    exact restore.trans ((call_reg base (entered c.cpu) 9 (by decide) (by decide)).trans ready.savedOutput)
  · have restore : s.reg 18#5 = (powerEntry base c.cpu).reg 18#5 := value.saved 3
    rw [same, view_register] at restore
    exact restore.trans ((call_reg base (entered c.cpu) 18 (by decide) (by decide)).trans ready.savedInput)
  · intro p
    exact (restored.perm p).trans (Crypto.BlsFpPow.RISCV64.Standard.Replay.keeps_perm setup p)
  · intro p n grant
    exact power_read restored p n (poly_read setup p n grant)
  · intro p inside
    exact remains p (no_saved_write c p inside)
  · intro p outside
    exact (remains p (fun owns => outside (power_exclusive_inside c p owns))).trans (prelude_bytes c p outside)

  · intro e member a belongs p output wrote
    have rights := path.borrowed (powerInvocation c setup).permissions e member a belongs
    have own : (powerScope base c.cpu).exclusive p := rights.2.1 p wrote
    exact c.stackOutput p ⟨power_exclusive_inside c p own, output⟩

theorem power_serial {base : Addr} (c : Invocation base) {front : List (List Access)}
    (setup : Replay Crypto.BlsFpSqrt.Standard.riscvInstructions base c.cpu (entry ++ [call 0]) front (powerEntry base c.cpu)) :
    ∃ out events, events.length ≤ Crypto.BlsFpPow.RISCV64.Standard.instructionBound ∧
      Crypto.BlsFpPow.RISCV64.Standard.Native (calleeBase base 0) (powerEntry base c.cpu) events out ∧
      Powered c out ∧ ∀ e ∈ events, ∀ a ∈ e, ∀ p, (outputArea c.cpu).Contains p → ¬(memoryEvent a).writes p := by
  let invocation := powerInvocation c setup
  have self : Crypto.BlsFpPow.RISCV64.Standard.SamePublic invocation invocation := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, events, count, run, _, facts, _⟩ := Crypto.BlsFpPow.RISCV64.Standard.paired self
  obtain ⟨actual, restored, result, safe⟩ := restored_balance c setup run facts
  exact ⟨actual, events, count, restored, result, safe⟩

end Crypto.BlsFpSqrt.RISCV64.Standard
