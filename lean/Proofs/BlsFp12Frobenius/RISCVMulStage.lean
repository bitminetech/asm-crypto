import Proofs.BlsFp12Frobenius.RISCVMulInputs
import Proofs.BlsFp2MulStandard.RISCVTrace

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp6Neg (readFp2 fp2Region)
open Crypto.BlsFp6Mul (product product_reference)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_register)

structure ProductResult (base : Addr) (initial before out : CPU) (i : Fin 6) : Prop where
  pc : out.pc = base + 122#64
  pointers : Pointers base initial out i.val
  registers : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = before.reg r
  status : out.reg 10#5 = 0#64
  value : (readFp2 out.mem (laneAddr (output initial) i)).values =
    product (readFp2 before.mem (scratch initial)).values (table (degree i)).values
  frame : ∀ p, ¬ (child initial).Contains p → ¬ (fp2Region (laneAddr (output initial) i)).Contains p →
    out.mem.cells p = before.mem.cells p

set_option maxRecDepth 16500 in
set_option maxHeartbeats 6500000 in
theorem multiply_stage {base : Addr} (c : Invocation base) {s : CPU} {events}
    (prior : Path base c.cpu events s) (i : Fin 6) (ready : MultiplyReady base c.cpu s i)
    (known : Pointers base c.cpu s i.val) :
    ∃ out, Path base s (nativeEvents (BlsFp2MulStandard.RISCV64.trace (multiply_inputs c prior i ready).cpu)) out ∧
      ProductResult base c.cpu s out i := by
  let sc := BlsFp2MulStandard.RISCV64.parameters s
  let inner := multiply_inputs c prior i ready
  obtain ⟨linked, result⟩ := BlsFp2MulStandard.RISCV64.full_execution inner
  obtain ⟨out, path, registers, unchanged⟩ := restore_multiply (scope := sc) linked (show inner.cpu.pc = s.pc from rfl) s rfl
  have reg (r : Reg) :
      (BlsFp2MulStandard.RISCV64.complete inner.cpu).reg r = out.reg r :=
    (congrArg (fun x : CPU => x.reg r) registers).trans (view_register _ _ _)
  have saved (k : Fin 13) : out.reg (frameSlot k.val).register = s.reg (frameSlot k.val).register :=
    (reg _).symm.trans (result.saved k)
  have ret : out.pc = base + 122#64 :=
    (congrArg CPU.pc registers).symm.trans (result.returns.trans ready.link)
  have pointers : Pointers base c.cpu out i.val :=
    ⟨(saved 2).trans known.result, (saved 3).trans known.input, (saved 4).trans known.table,
      (saved 5).trans known.count, (reg _).symm.trans (result.stack.trans known.work)⟩
  have platform (r : Reg) (p : r = 3#5 ∨ r = 4#5) : out.reg r = s.reg r := by
    rcases p with rfl | rfl
    · exact (reg _).symm.trans result.platform.1
    · exact (reg _).symm.trans result.platform.2
  refine ⟨out, by simpa only [List.append_nil] using Path.multiply ready.pc path (.nil out),
    ⟨ret, pointers, platform, (reg _).symm.trans result.status, ?_, ?_⟩⟩
  · have numeric := result.value
    change (readFp2 (BlsFp2MulStandard.RISCV64.complete inner.cpu).mem (s.reg 12#5)).values =
      BlsFp2MulStandard.ethlibReference (readFp2 inner.cpu.mem (s.reg 10#5)).bytes
        (readFp2 inner.cpu.mem (s.reg 11#5)).bytes at numeric
    change (readFp2 (BlsFp2MulStandard.RISCV64.complete inner.cpu).mem (s.reg 12#5)).values =
      BlsFp2MulStandard.ethlibReference (readFp2 (BlsFp6Mul.RISCV64.restrictMem sc s.mem) (s.reg 10#5)).bytes
        (readFp2 (BlsFp6Mul.RISCV64.restrictMem sc s.mem) (s.reg 11#5)).bytes at numeric
    rw [congrArg CPU.mem registers, view_mem, view_fp2, view_fp2, view_fp2, ready.dst, ready.temp, ready.factor,
      prior.powers c, BlsFp2MulStandard.ethlib_agreement _ _
        (by rw [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words]; exact ready.canonical.1)
        (by rw [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words]; exact ready.canonical.2)
        (by rw [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words]; exact (table_canonical _).1)
        (by rw [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words]; exact (table_canonical _).2),
      ← product_reference] at numeric
    simpa only [BlsFp6MulV.representative, BlsFp2Add.Coefficients.bytes,
      BlsFp2Add.Coefficients.values, BlsFpNeg.ofLE_words] using numeric
  · intro p stackAway resultAway
    apply unchanged p
    rintro (hit | hit)
    · apply resultAway
      change (fp2Region (s.reg 12#5)).Contains p at hit
      exact ready.dst ▸ hit
    · exact stackAway (callee_stack ready.sp ▸ hit)

end Crypto.BlsFp12Frobenius.RISCV64
