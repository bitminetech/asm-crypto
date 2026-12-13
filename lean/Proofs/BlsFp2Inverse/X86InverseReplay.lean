import Proofs.BlsFp2Inverse.X86Entry
import Proofs.BlsFpInverse.X86StandardLinked

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

abbrev InverseInvocation := Crypto.BlsFpInverse.X86_64.Standard.Invocation
abbrev InverseNative {fast : Bool} {base : Val} (c : InverseInvocation fast base) := Crypto.BlsFpInverse.X86_64.Standard.Native c
abbrev childScope := Crypto.BlsFpInverse.X86_64.Standard.scope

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

def inverseAt (fast : Bool) (base : Val) : Val :=
  base + BitVec.ofInt 64 (if fast then x86ShaInverseDelta else x86InverseDelta)

theorem nested_product_address (fast : Bool) (base : Val) :
    Crypto.BlsFpInverse.X86_64.Standard.multiplyAt fast (inverseAt fast base) =
      base + BitVec.ofInt 64 (if fast then x86ShaMulDelta else x86MulDelta) := by
  cases fast <;>
    unfold Crypto.BlsFpInverse.X86_64.Standard.multiplyAt Crypto.BlsFpPow.X86_64.Standard.calleeBase
      Crypto.BlsFpInverse.X86_64.Standard.powAt inverseAt <;>
    simp only [BitVec.add_assoc] <;> rfl

end Crypto.BlsFp2Inverse.X86_64
