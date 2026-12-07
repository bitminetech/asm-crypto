import Proofs.BlsPsi2.RISCVScaleAdmission
import Proofs.BlsFp6Mul.RISCVViewReplay
import Proofs.BlsFp2MulFp.RISCVTrace

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFp6Mul.RISCV64 (view restore_replay)
open Crypto.BlsFp2MulFp.RISCV64 (Path Invocation NativeResult)

private theorem restore_scale {scope : BorrowScope} {start small final : CPU} {events}
    (path : Path start small events final) (actual : CPU) (matchView : small = view scope actual) :
    ∃ out, Path start actual events out ∧ final = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual,.nil _,matchView,fun _ _ => rfl⟩
  | segment i front _ ih =>
    obtain ⟨mid,a,same,first⟩ := restore_replay front actual matchView
    obtain ⟨out,b,facts,last⟩ := ih mid same
    exact ⟨out,.segment i a b,facts,fun p no => (last p no).trans (first p no)⟩

structure ScaleResult {base : Addr} (c : Crypto.BlsPsi2.RISCV64.Invocation base)
    (t out : CPU) (events : List (List Access)) : Prop where
  circuit : Path (scaleView t) t events out
  returned : out.pc = base+88#64
  stack : out.reg 2 = t.reg 2
  stable : ∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
    t.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register
  platform : out.reg 3 = t.reg 3 ∧ out.reg 4 = t.reg 4
  value : (Crypto.BlsFp2Mul.coeffs out.mem (temporary (pointArea c.cpu).base).base).values =
    Crypto.BlsFp2MulFp.reference (Crypto.BlsFp2Mul.coeffs t.mem (scratch c.cpu).base).bytes
      (Crypto.BlsFpNeg.ARM64.readWords t.mem (scalarArea base).base).bytes
  unchanged : ∀ p, ¬(temporary (pointArea c.cpu).base).Contains p → ¬(scaleFrame c.cpu).Contains p →
    out.mem.cells p = t.mem.cells p

set_option maxRecDepth 14000 in
theorem scale_run {base : Addr} {c : Crypto.BlsPsi2.RISCV64.Invocation base} {s t : CPU}
    (e : ScaleEntry c s t)
    (canonical : (Crypto.BlsFp2MulFp.RISCV64.inputCoefficients t.mem (scratch c.cpu).base).canonical) :
    ∃ out, ScaleResult c t out (Crypto.BlsFp2MulFp.RISCV64.trace (scaleView t)) := by
  let inv := scale_invocation e canonical
  obtain ⟨short,result⟩ := Crypto.BlsFp2MulFp.RISCV64.full_execution inv
  obtain ⟨out,actual,agree,unchanged⟩ := restore_scale short t rfl
  let geo := scale_geometry e
  have pc : out.pc = (Crypto.BlsFp2MulFp.RISCV64.complete (scaleView t)).pc := (congrArg CPU.pc agree).symm
  have registers (r : Crypto.RISCV64.Reg) :
      out.reg r = (Crypto.BlsFp2MulFp.RISCV64.complete (scaleView t)).reg r :=
    (congrArg (fun cpu : CPU => cpu.reg r) agree).symm
  have sc : Crypto.BlsFp2MulFp.RISCV64.parameters (scaleView t) = Crypto.BlsFp2MulFp.RISCV64.parameters t := scale_scope_same t
  refine ⟨out,⟨actual,pc.trans (result.returns.trans e.exit), (registers 2).trans result.stack,
    fun i => (registers _).trans (result.saved i),
    ⟨(registers 3).trans result.platform.1,(registers 4).trans result.platform.2⟩,?_,?_⟩⟩
  · have left : (Crypto.BlsFp2MulFp.RISCV64.layout (scaleView t)).output =
        (temporary (pointArea c.cpu).base).base := congrArg Region.base geo.dst
    have right : (Crypto.BlsFp2MulFp.RISCV64.layout (scaleView t)).input =
        (scratch c.cpu).base := (congrArg Region.base geo.src).trans (BitVec.add_zero _)
    have constant : (Crypto.BlsFp2MulFp.RISCV64.layout (scaleView t)).scalar = (scalarArea base).base :=
      congrArg Region.base geo.scalar
    have value := result.value
    change (Crypto.BlsFp2Mul.coeffs (Crypto.BlsFp2MulFp.RISCV64.complete (scaleView t)).mem
          (Crypto.BlsFp2MulFp.RISCV64.layout (scaleView t)).output).values =
      Crypto.BlsFp2MulFp.reference (Crypto.BlsFp2Mul.coeffs (scaleView t).mem
        (Crypto.BlsFp2MulFp.RISCV64.layout (scaleView t)).input).bytes
        (Crypto.BlsFpNeg.ARM64.readWords (scaleView t).mem (Crypto.BlsFp2MulFp.RISCV64.layout (scaleView t)).scalar).bytes at value
    rw [left,right,constant] at value
    have visible : Crypto.BlsFp2MulFp.RISCV64.complete (scaleView t) = view (scaleScope t) out := agree
    rw [visible] at value
    change (Crypto.BlsFp2Mul.coeffs (Crypto.BlsFp6Mul.RISCV64.restrictMem (scaleScope t) out.mem)
      (temporary (pointArea c.cpu).base).base).values =
      Crypto.BlsFp2MulFp.reference (Crypto.BlsFp2Mul.coeffs (Crypto.BlsFp6Mul.RISCV64.restrictMem (scaleScope t) t.mem)
        (scratch c.cpu).base).bytes (Crypto.BlsFpNeg.ARM64.readWords
          (Crypto.BlsFp6Mul.RISCV64.restrictMem (scaleScope t) t.mem) (scalarArea base).base).bytes at value
    unfold Crypto.BlsFp2Mul.coeffs at value
    simpa only [Crypto.BlsFp6Mul.RISCV64.default_view_read_words] using value
  · intro p dst stack
    apply unchanged
    rw [← sc]
    change ¬((Crypto.BlsFp2MulFp.RISCV64.destination (scaleView t)).Contains p ∨
      (Crypto.BlsFp2MulFp.RISCV64.stack (scaleView t)).Contains p)
    rw [geo.dst,geo.stack]
    exact not_or.mpr ⟨dst,stack⟩

end Crypto.BlsPsi2.RISCV64
