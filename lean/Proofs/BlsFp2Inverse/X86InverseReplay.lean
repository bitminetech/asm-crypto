import Proofs.BlsFp2Inverse.X86Entry
import Proofs.BlsFpInverse.X86Linked

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

abbrev InverseInvocation := Crypto.BlsFpInverse.X86_64.Invocation
abbrev InverseNative {base : Val} (c : InverseInvocation base) := Crypto.BlsFpInverse.X86_64.Native c
abbrev childScope := Crypto.BlsFpInverse.X86_64.scope

structure ScopeFits (inner outer : BorrowScope) : Prop where
  reads : ∀ p, inner.protected p → outer.protected p
  writes : ∀ p, inner.exclusive p → outer.exclusive p

theorem ScopeFits.authority {inner outer : BorrowScope} (fit : ScopeFits inner outer)
    {a : Authority} (grant : ScopedAuthority inner a) : ScopedAuthority outer a :=
  ⟨fun p h => fit.reads p (grant.read p h), fun p h => fit.writes p (grant.write p h),
    fun p h => fit.reads p (grant.exec p h)⟩

theorem ScopeFits.access {inner outer : BorrowScope} (fit : ScopeFits inner outer)
    {e : AccessEvent} (grant : CallAccess inner e) : CallAccess outer e :=
  ⟨fun p h => fit.reads p (grant.1 p h), fun p h => fit.writes p (grant.2.1 p h), grant.2.2⟩

inductive InverseSchedule {base : Val} (c : InverseInvocation base) {scope : BorrowScope}
    (env : Environment scope) : Nat → Cpu → List Event → Cpu → Prop where
  | done (tick : Nat) (s : Cpu) : InverseSchedule c env tick s [] s
  | wrapper {tick : Nat} {s t out : Cpu} {front back : List Event}
      (execute : Crypto.BlsFpInverse.X86_64.WrapperSchedule base c.authority env tick s front t)
      (rest : InverseSchedule c env (tick + front.length) t back out) :
      InverseSchedule c env tick s (front ++ back) out
  | power {tick : Nat} {s t out : Cpu} {front back : List Event}
      (execute : Crypto.BlsFpPow.X86_64.LinkedSchedule (Crypto.BlsFpInverse.X86_64.powAt base)
        (Crypto.BlsFpInverse.X86_64.powerAuthority c) env tick s front t)
      (rest : InverseSchedule c env (tick + front.length) t back out) :
      InverseSchedule c env tick s (front ++ back) out

theorem schedule_inverse {base : Val} {c : InverseInvocation base} {s out : Cpu} {trace : List Event}
    (walk : InverseNative c s trace out) {scope : BorrowScope} (env : Environment scope)
    (fit : ScopeFits (childScope base c.cpu) scope) (tick : Nat)
    (mem : Mem) (same : KeepsBorrowed scope s.mem.read mem.read) :
    ∃ memory, InverseSchedule c env tick {s with mem := mem} trace {out with mem := memory} ∧
      KeepsBorrowed scope out.mem.read memory.read := by
  have covered (img : Crypto.BlsFpInverse.X86_64.Image) (j : Nat)
      (fits : j < byteLength (Crypto.BlsFpInverse.X86_64.instructions img)) :
      scope.protected (Crypto.BlsFpInverse.X86_64.imageBase base img + BitVec.ofNat 64 j) :=
    fit.reads _ (Crypto.BlsFpInverse.X86_64.code_held c img j fits)
  induction walk generalizing tick mem with
  | done => exact ⟨mem, .done _ _, same⟩
  | @wrapper s t out front back first rest ih =>
    obtain ⟨middle, began, holds⟩ := first.scheduled env (fit.authority c.permissions)
      (covered .inverse) tick mem same
    obtain ⟨final, finish, held⟩ := ih (tick + front.length) middle holds
    exact ⟨final, .wrapper began finish, held⟩
  | @power s t out front back first rest ih =>
    have callee : ∀ j < byteLength Crypto.BlsFpMul.x86Instructions,
        scope.protected (Crypto.BlsFpPow.X86_64.calleeBase (Crypto.BlsFpInverse.X86_64.powAt base) +
          BitVec.ofNat 64 j) := by
      rw [Crypto.BlsFpInverse.X86_64.product_base]
      exact covered .multiply
    obtain ⟨middle, began, holds⟩ := first.scheduled env
      (fit.authority (Crypto.BlsFpInverse.X86_64.child_authority_parent c))
      (covered .power) callee tick mem same
    obtain ⟨final, finish, held⟩ := ih (tick + front.length) middle holds
    exact ⟨final, .power began finish, held⟩

theorem inverse_accesses {base : Val} {c : InverseInvocation base} {s out : Cpu} {trace : List Event}
    (walk : InverseNative c s trace out) {scope : BorrowScope}
    (fit : ScopeFits (childScope base c.cpu) scope) :
    ∀ e ∈ trace, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) :=
  fun e seen => fit.access (walk.borrowed e seen)

def inverseAt (base : Val) : Val := base + BitVec.ofInt 64 x86InverseDelta

theorem nested_product_address (base : Val) :
    Crypto.BlsFpInverse.X86_64.multiplyAt (inverseAt base) = base + BitVec.ofInt 64 x86MulDelta := by
  unfold Crypto.BlsFpInverse.X86_64.multiplyAt Crypto.BlsFpPow.X86_64.calleeBase
    Crypto.BlsFpInverse.X86_64.powAt inverseAt
  simp only [BitVec.add_assoc]
  rfl

end Crypto.BlsFp2Inverse.X86_64
