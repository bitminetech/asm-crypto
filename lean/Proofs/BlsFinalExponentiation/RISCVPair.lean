import Proofs.BlsFinalExponentiation.RISCVProducts
import Proofs.BlsFinalExponentiation.RISCVAutomorphisms
import Proofs.BlsFinalExponentiation.RISCVConjugate

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (BorrowScope)

def CallReady (base : Addr) (s : CPU) (a : BorrowScope) : Op → Prop
  | .inverse => ∃ c : BlsFp12Inverse.RISCV64.Invocation base, c.cpu = s ∧ c.ambient = a
  | .conjugate => ∃ c : BlsFp12Conjugate.RISCV64.AmbientInvocation base, c.cpu = s
  | .multiply _ => ∃ c : BlsFp12MulStandard.RISCV64.Invocation base, c.cpu = s ∧ c.ambient = a
  | .frobenius => ∃ c : BlsFp12Frobenius.RISCV64.Ambient.Call base, c.cpu = s
  | .power e => (∃ c : BlsFp12CyclotomicPow.RISCV64.Ambient.Call base, c.cpu = s) ∧
    BlsFp12CyclotomicPow.RISCV64.exponent s = BitVec.ofNat 64 e.value

theorem child_pair {x y : CPU} {a b : BorrowScope} {l : Layout} {st : Stage} {s t : CPU}
    (left : AtCall x l st s) (right : AtCall y l st t) (sp : s.reg 2#5 = t.reg 2#5)
    (pc : x.pc = y.pc) (first : CallReady s.pc s a st.site.op) (second : CallReady t.pc t b st.site.op) :
    Paired x y a b l st.site s t := by
  rw [left.pc,pc] at first
  rw [right.pc] at second
  cases op : st.site.op with
  | inverse =>
    rw [op, CallReady] at first second
    obtain ⟨c,rfl,rfl⟩ := first
    obtain ⟨d,rfl,rfl⟩ := second
    exact inverse_pair c d op left right sp pc
  | conjugate =>
    rw [op, CallReady] at first second
    obtain ⟨c,rfl⟩ := first
    obtain ⟨d,rfl⟩ := second
    exact conjugate_pair c d op left right sp pc
  | multiply r =>
    rw [op, CallReady] at first second
    obtain ⟨c,rfl,rfl⟩ := first
    obtain ⟨d,rfl,rfl⟩ := second
    exact multiply_pair c d op left right sp pc
  | frobenius =>
    rw [op, CallReady] at first second
    obtain ⟨c,rfl⟩ := first
    obtain ⟨d,rfl⟩ := second
    exact frobenius_pair c d op left right sp pc
  | power e =>
    rw [op, CallReady] at first second
    obtain ⟨⟨c,rfl⟩,u⟩ := first
    obtain ⟨⟨d,rfl⟩,v⟩ := second
    exact power_pair c d op left right sp pc u v

end Crypto.BlsFinalExponentiation.RISCV64
