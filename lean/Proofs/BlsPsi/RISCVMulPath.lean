import Proofs.BlsPsi.RISCVMulAdmission
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsFp6Mul.RISCV64 (view restore_replay)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)

namespace Mul
export Crypto.BlsFp2MulStandard.RISCV64 (Path SamePublic NativeResult full_execution public_trace complete trace)
end Mul

inductive MultiplyPath {base : Addr} (c : Invocation base) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : MultiplyPath c s [] s
  | segment {s t u : CPU} {first rest : List (List Access)} (i : Mul.Image) (ctx : Context c s) :
      Replay i.bytes ((Image.multiply i).address c.cpu base) s first t →
      MultiplyPath c t rest u → MultiplyPath c s (first ++ rest) u

private theorem child_code_address {base : Addr} {c : Invocation base} {origin : CPU}
    (pc : origin.pc = Child.mulX.base base) (i : Mul.Image) :
    i.addr origin = (Image.multiply i).address c.cpu base := by
  cases i <;> simp only [Crypto.BlsFp2MulStandard.RISCV64.Image.addr,Image.address,withCode,pc]

theorem restore_multiply {base : Addr} (c : Invocation base) {child small output : CPU}
    {events : List (List Access)} {borrow : BorrowScope}
    (path : Mul.Path child small events output)
    (taken : child.pc = Child.mulX.base base)
    (actual : CPU) (same : small = view borrow actual) (ctx : Context c actual) :
    ∃ out, MultiplyPath c actual events out ∧ output = view borrow out ∧ Context c out ∧
      ∀ p, ¬borrow.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual,.nil _,same,ctx,fun _ _ => rfl⟩
  | segment i one _ ih =>
    obtain ⟨mid,replay,viewMid,keepFirst⟩ := restore_replay one actual same
    have located : Replay i.bytes ((Image.multiply i).address c.cpu base) actual _ mid :=
      child_code_address (c := c) taken i ▸ replay
    obtain ⟨out,tail,viewOut,ctxOut,keepLast⟩ := ih mid viewMid (ctx.advance located)
    exact ⟨out,.segment i ctx located tail,viewOut,ctxOut,fun p away => (keepLast p away).trans (keepFirst p away)⟩

theorem multiply_path {base : Addr} {c : Invocation base} {s : CPU} {y : Bool}
    (g : MulCoordinates c y s) (ctx : Context c s) (values : MultiplyValues c s) :
    let inner := multiply_inputs c g ctx values
    ∃ out, MultiplyPath c s (Mul.trace inner.cpu) out ∧
      Mul.NativeResult inner.toResources (Mul.complete inner.cpu) ∧
      Mul.complete inner.cpu = view (Mul.parameters s) out ∧ Context c out ∧
      ∀ p, ¬(Mul.parameters s).exclusive p → out.mem.cells p = s.mem.cells p := by
  let inner := multiply_inputs c g ctx values
  obtain ⟨native,result⟩ := Mul.full_execution inner
  obtain ⟨out,execution,agrees,ctxOut,kept⟩ := restore_multiply c native g.pc s rfl ctx
  exact ⟨out,execution,result,agrees,ctxOut,kept⟩

end Crypto.BlsPsi.RISCV64
