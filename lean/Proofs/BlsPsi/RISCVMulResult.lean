import Proofs.BlsPsi.RISCVMulSail

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.BlsPsi2 (readCoordinate)
open Crypto.BlsFp6Mul.RISCV64 (view view_register view_mem restrictMem restricted_read64)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

structure MultiplyReturned {base : Addr} (c : Invocation base) (y : Bool) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 ((mulSite y).site + 4)
  sp : t.reg 2 = c.cpu.reg 2-400#64
  value : readCoordinate t.mem (workCoordinate c.cpu y).base =
    BlsFp6Mul.product (readCoordinate s.mem (multiplierSlice base y).base)
      (readCoordinate s.mem (temporary c.cpu).base)
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  platform : t.reg 3 = s.reg 3 ∧ t.reg 4 = s.reg 4
  frame : ∀ p, ¬(workCoordinate c.cpu y).Contains p → ¬(multiplyStack c.cpu).Contains p →
    t.mem.cells p = s.mem.cells p
  context : Context c t

private theorem coordinate_view (borrow : BorrowScope) (s : CPU) (p : Addr) :
    readCoordinate (view borrow s).mem p = readCoordinate s.mem p := by
  simp only [readCoordinate,view_mem,Crypto.BlsFp6Neg.readFp2,BlsFpNeg.ARM64.readWords,
    restricted_read64,BlsFp6MulV.representative,BlsFp2Add.Coefficients.bytes]

set_option maxRecDepth 16000 in
theorem multiply_result {base : Addr} {c : Invocation base} {s : CPU} {y : Bool}
    (g : MulCoordinates c y s) (ctx : Context c s) (values : MultiplyValues c s) :
    let inner := multiply_inputs c g ctx values
    ∃ out, MultiplyPath c s (Mul.trace inner.cpu) out ∧ MultiplyReturned c y s out := by
  let inner := multiply_inputs c g ctx values
  obtain ⟨out,path,result,agrees,ctxOut,kept⟩ := multiply_path g ctx values
  have pc := (congrArg CPU.pc agrees).symm.trans result.returns
  have reg (r : Reg) : out.reg r = (Mul.complete inner.cpu).reg r :=
    (view_register _ out r).symm.trans (congrArg (fun s : CPU => s.reg r) agrees).symm
  have repr (f : BlsFp2Add.Coefficients) : BlsFp6MulV.representative f.bytes = f.values := by
    unfold BlsFp6MulV.representative BlsFp2Add.Coefficients.bytes BlsFp2Add.Coefficients.values
    rw [BlsFpNeg.ofLE_words,BlsFpNeg.ofLE_words]
  have value := result.value
  rw [BlsFp2MulStandard.ethlib_agreement _ _
    (by simpa only [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words] using inner.leftCanonical.1)
    (by simpa only [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words] using inner.leftCanonical.2)
    (by simpa only [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words] using inner.rightCanonical.1)
    (by simpa only [BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words] using inner.rightCanonical.2),
    ← BlsFp6Mul.product_reference,repr,repr] at value
  have dst : s.reg 12 = (workCoordinate c.cpu y).base := congrArg Region.base g.target
  have left : s.reg 10 = (multiplierSlice base y).base := congrArg Region.base g.left
  have right : s.reg 11 = (temporary c.cpu).base := congrArg Region.base g.right
  change readCoordinate (Mul.complete inner.cpu).mem (s.reg 12) =
    BlsFp6Mul.product (readCoordinate (view (Mul.parameters s) s).mem (s.reg 10))
      (readCoordinate (view (Mul.parameters s) s).mem (s.reg 11)) at value
  rw [agrees,coordinate_view,coordinate_view,coordinate_view,dst,left,right] at value
  refine ⟨out,path,⟨pc.trans g.link,(reg 2).trans (result.stack.trans g.sp),value,
    fun i => (reg _).trans (result.saved i),⟨(reg 3).trans result.platform.1,(reg 4).trans result.platform.2⟩,
    ?_,ctxOut⟩⟩
  intro p target stack
  apply kept p
  intro held
  exact held.elim (fun h => target (g.target ▸ h)) (fun h => stack (g.stack ▸ h))

end Crypto.BlsPsi.RISCV64
