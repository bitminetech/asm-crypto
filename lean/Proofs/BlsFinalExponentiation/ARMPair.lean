import Proofs.BlsFinalExponentiation.ARMViews

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul.ARM64 (view view_mem)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Arm64 (State)

def CallReady (base : Word) (s : State) : Op → Prop
  | .inverse => ∃ c : BlsFp12Inverse.ARM64.Invocation (inverseBase base), c.cpu = s
  | .multiply _ => ∃ c : BlsFp12MulStandard.ARM64.Invocation (multiplyBase base), c.cpu = s
  | .frobenius => ∃ c : BlsFp12Frobenius.ARM64.Ambient.Call (frobeniusBase base), c.cpu = s
  | .conjugate => ∃ c : BlsFp12Conjugate.ARM64.AmbientInvocation (conjugateBase base), c.cpu = s
  | .power e => (∃ c : BlsFp12CyclotomicPow.ARM64.Ambient.Call (powerBase base), c.cpu = s) ∧
    BlsFp12CyclotomicPow.ARM64.exponent s = BitVec.ofNat 64 e.value

theorem child_pair {base : Word} {l : Layout} {st : Stage} {s t : State}
    (left : AtCall base l st s) (right : AtCall base l st t) (sp : s.sp = t.sp)
    (first : CallReady base s st.site.op) (second : CallReady base t st.site.op) :
    Paired base l st.site s t := by
  cases op : st.site.op with
  | inverse =>
    rw [op, CallReady] at first second
    obtain ⟨c,rfl⟩ := first
    obtain ⟨d,rfl⟩ := second
    exact inverse_pair c d op left right sp
  | multiply r =>
    rw [op, CallReady] at first second
    obtain ⟨c,rfl⟩ := first
    obtain ⟨d,rfl⟩ := second
    exact multiply_pair c d op left right sp
  | conjugate =>
    rw [op, CallReady] at first second
    obtain ⟨c,rfl⟩ := first
    obtain ⟨d,rfl⟩ := second
    obtain ⟨x,hx⟩ := BlsFp12Conjugate.ARM64.scoped_entry c
    obtain ⟨y,hy⟩ := BlsFp12Conjugate.ARM64.scoped_entry d
    have run := conjugate_pair (l := l) x y op (by rw [hx]; exact left.viewed _)
      (by rw [hy]; exact right.viewed _) (by rw [hx,hy]; exact sp)
    rw [hx,hy] at run
    exact run.unview
  | frobenius =>
    rw [op, CallReady] at first second
    obtain ⟨c,rfl⟩ := first
    obtain ⟨d,rfl⟩ := second
    obtain ⟨x,hx⟩ := BlsFp12Frobenius.ARM64.Ambient.scoped_entry c
    obtain ⟨y,hy⟩ := BlsFp12Frobenius.ARM64.Ambient.scoped_entry d
    have run := frobenius_pair (l := l) x y op (by rw [hx]; exact left.viewed _)
      (by rw [hy]; exact right.viewed _) (by rw [hx,hy]; exact sp) c.alignedCode
    rw [hx,hy] at run
    exact run.unview
  | power e =>
    rw [op, CallReady] at first second
    obtain ⟨⟨c,rfl⟩,ec⟩ := first
    obtain ⟨⟨d,rfl⟩,ed⟩ := second
    obtain ⟨x,hx⟩ := BlsFp12CyclotomicPow.ARM64.Ambient.scoped_entry c
    obtain ⟨y,hy⟩ := BlsFp12CyclotomicPow.ARM64.Ambient.scoped_entry d
    have run := power_pair (l := l) x y op (by rw [hx]; exact left.viewed _)
      (by rw [hy]; exact right.viewed _) (by rw [hx,hy]; exact sp)
      (by rw [hx,BlsFp12CyclotomicPow.ARM64.exponent,view_mem,restricted_read64]; exact ec)
      (by rw [hy,BlsFp12CyclotomicPow.ARM64.exponent,view_mem,restricted_read64]; exact ed)
    rw [hx,hy] at run
    exact run.unview

end Crypto.BlsFinalExponentiation.ARM64
