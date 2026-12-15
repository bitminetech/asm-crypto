import Proofs.BlsFp12Inverse.X86Ambient
import Proofs.BlsFp12MulStandard.X86Ambient
import Proofs.BlsFp12Frobenius.X86Ambient
import Proofs.BlsFp12CyclotomicPow.X86Ambient
import Proofs.BlsFinalExponentiation.X86Products
import Proofs.BlsFinalExponentiation.X86Automorphisms
import Proofs.BlsFinalExponentiation.X86Conjugate

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable [FeatureProfile]

def CallReady (base : Val) (s : Cpu) (a : Authority) : Op → Prop
  | .inverse => ∃ c : BlsFp12Inverse.X86_64.Ambient.Call base, c.cpu = s ∧ c.authority = a
  | .conjugate => ∃ c : BlsFp12Conjugate.X86_64.Invocation base, c.cpu = s ∧ c.authority = a
  | .multiply _ => ∃ c : BlsFp12MulStandard.X86_64.Ambient.Call base, c.cpu = s ∧ c.authority = a
  | .frobenius => ∃ c : BlsFp12Frobenius.X86_64.Ambient.Call base, c.cpu = s ∧ c.authority = a
  | .power e => (∃ c : BlsFp12CyclotomicPow.X86_64.Ambient.Call base, c.cpu = s ∧ c.authority = a) ∧
    BlsFp12CyclotomicPow.X86_64.exponent s = BitVec.ofNat 64 e.value


theorem child_pair {x y : Cpu} {a b : Authority} {l : Layout} {st : Stage} {s t : Cpu}
    (left : AtCall x l st s) (right : AtCall y l st t) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (pc : x.rip = y.rip) (first : CallReady s.rip s a st.site.op) (second : CallReady t.rip t b st.site.op) :
    Paired x y a b l st.site s t := by
  rw [left.pc,pc] at first
  rw [right.pc] at second
  cases op : st.site.op with
  | inverse =>
    rw [op, CallReady] at first second
    obtain ⟨c,rfl,rfl⟩ := first
    obtain ⟨d,rfl,rfl⟩ := second
    obtain ⟨u,hu,gu⟩ := BlsFp12Inverse.X86_64.Ambient.scoped_entry c
    obtain ⟨v,hv,gv⟩ := BlsFp12Inverse.X86_64.Ambient.scoped_entry d
    have run := inverse_pair (x := x) (y := y) (l := l) u v op (by rw [hu]; exact left)
      (by rw [hv]; exact right) (by rw [hu,hv]; exact sp) pc gu gv
    rw [hu,hv] at run
    exact run
  | conjugate =>
    rw [op, CallReady] at first second
    obtain ⟨c,rfl,rfl⟩ := first
    obtain ⟨d,rfl,rfl⟩ := second
    exact conjugate_pair c d op left right sp pc
      ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩
      ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩
  | multiply r =>
    rw [op, CallReady] at first second
    obtain ⟨c,rfl,rfl⟩ := first
    obtain ⟨d,rfl,rfl⟩ := second
    obtain ⟨u,hu,gu⟩ := BlsFp12MulStandard.X86_64.Ambient.scoped_entry c
    obtain ⟨v,hv,gv⟩ := BlsFp12MulStandard.X86_64.Ambient.scoped_entry d
    have run := multiply_pair (x := x) (y := y) (l := l) u v op (by rw [hu]; exact left)
      (by rw [hv]; exact right) (by rw [hu,hv]; exact sp) pc gu gv
    rw [hu,hv] at run
    exact run
  | frobenius =>
    rw [op, CallReady] at first second
    obtain ⟨c,rfl,rfl⟩ := first
    obtain ⟨d,rfl,rfl⟩ := second
    obtain ⟨u,hu,gu⟩ := BlsFp12Frobenius.X86_64.Ambient.scoped_entry c
    obtain ⟨v,hv,gv⟩ := BlsFp12Frobenius.X86_64.Ambient.scoped_entry d
    have run := frobenius_pair (x := x) (y := y) (l := l) u v op (by rw [hu]; exact left)
      (by rw [hv]; exact right) (by rw [hu,hv]; exact sp) pc gu gv
    rw [hu,hv] at run
    exact run
  | power e =>
    rw [op, CallReady] at first second
    obtain ⟨first,ec⟩ := first
    obtain ⟨second,ed⟩ := second
    obtain ⟨c,rfl,rfl⟩ := first
    obtain ⟨d,rfl,rfl⟩ := second
    obtain ⟨u,hu,gu⟩ := BlsFp12CyclotomicPow.X86_64.Ambient.scoped_entry c
    obtain ⟨v,hv,gv⟩ := BlsFp12CyclotomicPow.X86_64.Ambient.scoped_entry d
    have run := power_pair (x := x) (y := y) (l := l) u v op (by rw [hu]; exact left)
      (by rw [hv]; exact right) (by rw [hu,hv]; exact sp) pc gu gv
      (by rw [hu]; exact ec) (by rw [hv]; exact ed)
    rw [hu,hv] at run
    exact run

end Crypto.BlsFinalExponentiation.X86_64
