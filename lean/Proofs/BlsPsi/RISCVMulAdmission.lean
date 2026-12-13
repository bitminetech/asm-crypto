import Proofs.BlsPsi.RISCVMulWindows
import Proofs.BlsG2Affine.RISCVMulChild

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_read8 restricted_read64 restricted_exec
  restricted_scope restrict_reads restrict_writes default_view_read_words view_mem)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.ARM64.Imported (caller_region_contains_offset)

namespace Mul
export Crypto.BlsFp2MulStandard.RISCV64 (Placed Image inputCoefficients)
end Mul

structure MultiplyValues {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  left : (Mul.inputCoefficients s.mem (Mul.leftInput s).base).canonical
  right : (Mul.inputCoefficients s.mem (Mul.rightInput s).base).canonical

set_option maxRecDepth 18000 in
def multiply_resources {base : Addr} (c : Invocation base) {s : CPU} {y : Bool}
    (g : MulCoordinates c y s) (ctx : Context c s) (values : MultiplyValues c s) :
    Mul.Resources (Child.mulX.base base) := by
  let w := mul_windows c y
  have code (j : Mul.Image) : j.addr s = (Image.multiply j).address c.cpu base :=
    congrArg Region.base (g.code j)
  have leftApart (r : Region) (inside : ∀ p, r.Contains p → (frame c.cpu).Contains p) :
      r.Disjoint (multiplierSlice base y) :=
    fun p h => c.separated p (.inr (inside p h.1)) (.inr (.inl (.inl (w.leftIn p h.2))))
  have poolHeld (op) (p : Addr) (h : (Mul.constants s op).Contains p) : constantMember base c.cpu p :=
    .inr (.inr (.inl ⟨op, g.pool op ▸ h⟩))
  have poolSame (op) : ReadSame s.mem c.cpu.mem (mulPool base c.cpu op) :=
    fun p h => ctx.constant p (poolHeld op p ((g.pool op).symm ▸ h))
  refine {
    cpu := s, pc := g.pc
    placed := ⟨fun j => (code j).symm ▸ ctx.mapped.loaded (.multiply j),
      fun j => (code j).symm ▸ (ctx.mapped.sail (.multiply j)).executable,
      fun j => (code j).symm ▸ (ctx.mapped.grants (.multiply j)).align⟩
    grants := ?_
    codeValid := fun j => (g.code j).symm ▸ (c.mapped.sail (.multiply j)).window.noWrap
    constantValid := fun op => (g.pool op).symm ▸ (c.mulPoolWindow op).extent
    leftValid := g.left.symm ▸ w.left, rightValid := g.right.symm ▸ w.right
    resultValid := g.target.symm ▸ w.target, stackValid := g.stack.symm ▸ w.stack
    stackSepCode := fun j p h => c.separated p (.inr (w.stackIn p (g.stack ▸ h.1))) (.inl ⟨.multiply j,g.code j ▸ h.2⟩)
    resultSepCode := fun j p h => c.separated p (.inr (w.targetIn p (g.target ▸ h.1))) (.inl ⟨.multiply j,g.code j ▸ h.2⟩)
    stackSepPool := fun op p h => c.separated p (.inr (w.stackIn p (g.stack ▸ h.1))) (.inr (.inl (poolHeld op p h.2)))
    resultSepPool := fun op p h => c.separated p (.inr (w.targetIn p (g.target ▸ h.1))) (.inr (.inl (poolHeld op p h.2)))
    stackSepLeft := by rw [g.stack,g.left]; exact leftApart _ w.stackIn
    stackSepRight := by rw [g.stack,g.right]; exact w.stackRight
    stackSepResult := by rw [g.stack,g.target]; exact w.stackTarget
    outputLeft := by rw [g.target,g.left]; exact leftApart _ w.targetIn
    outputRight := by rw [g.target,g.right]; exact w.targetRight
    leftCanonical := values.left, rightCanonical := values.right
    alignedStack := (congrArg (fun addr : Addr => addr.toNat % 16) g.sp).trans w.spAligned
    alignedReturn := ?_
    alignedResult := (congrArg (fun r : Region => r.base.toNat % 8) g.target).trans w.targetAligned
    alignedLeft := (congrArg (fun r : Region => r.base.toNat % 8) g.left).trans w.leftAligned
    alignedRight := (congrArg (fun r : Region => r.base.toNat % 8) g.right).trans w.rightAligned
    modulusValue := ?_, negInverseValue := ?_ }
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [g.left]
      exact range_read w.left w.leftAligned (fun p h => ctx.canRead p (c.readConstants p (.inl (w.leftIn p h))))
    · rw [g.right]
      exact range_read w.right w.rightAligned (fun p h => ctx.canRead p (c.readStack p (w.rightIn p h)))
    · intro op
      rw [g.pool]
      exact range_read (c.mulPoolWindow op).extent (c.mulPoolWindow op).aligned
        (fun p h => ctx.canRead p (c.readConstants p (.inr (.inr (.inl ⟨op,h⟩)))))
    · rw [g.target]
      exact range_write w.target w.targetAligned (fun p h => ctx.canWrite p (c.writeStack p (w.targetIn p h)))
    · rw [g.stack]
      exact range_read w.stack w.stackAligned (fun p h => ctx.canRead p (c.readStack p (w.stackIn p h)))
    · rw [g.stack]
      exact range_write w.stack w.stackAligned (fun p h => ctx.canWrite p (c.writeStack p (w.stackIn p h)))
  · rw [g.link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have aligned : base.toNat % 2 = 0 := (c.mapped.grants .wrapper).align
    cases y
    · change (base.toNat + 124) % 2 = 0
      omega
    · change (base.toNat + 172) % 2 = 0
      omega
  · intro op
    rw [g.pool]
    exact ((poolSame op).limbs (c.mulPoolWindow op).extent
      (by cases op <;> first | exact Nat.le_refl 48 | exact (by decide : 48 ≤ 56))).trans (c.mulModulus op)
  · rw [g.pool]
    exact ((poolSame .multiply).word (c.mulPoolWindow .multiply).extent 48 (by decide : 48 + 8 ≤ 56)).trans c.mulInverse

noncomputable def multiply_inputs {base : Addr} (c : Invocation base) {s : CPU} {y : Bool}
    (g : MulCoordinates c y s) (ctx : Context c s) (values : MultiplyValues c s) :
    Mul.Invocation (Child.mulX.base base) :=
  Crypto.BlsFp2MulStandard.RISCV64.clipped (multiply_resources c g ctx values)

end Crypto.BlsPsi.RISCV64
