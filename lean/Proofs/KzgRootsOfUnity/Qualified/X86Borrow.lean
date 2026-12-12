import Proofs.KzgRootsOfUnity.Qualified.X86Invocation

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses)

theorem Invocation.wrapper_shared {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order)
    (r : Wrapper) (j : Nat) (h : j < byteLength r.bytes) :
    (scope base s order).shared (r.address base + BitVec.ofNat 64 j) := by
  have listed : wrapperArea base r ∈ fixedRegions base s := by cases r <;> simp [fixedRegions]
  exact ⟨_, listed, caller_region_contains_offset _ (c.fixedValid _ listed) j h⟩

theorem Invocation.multiply_shared {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order)
    (j : Nat) (h : j < byteLength Crypto.Kzg.FrMul.x86Instructions) :
    (scope base s order).shared (multiplyBase base + BitVec.ofNat 64 j) := by
  have listed : Crypto.Kzg.FrMul.X86_64.codeRegion (multiplyBase base) ∈ fixedRegions base s := by simp [fixedRegions]
  exact ⟨_, listed, caller_region_contains_offset _ (c.fixedValid _ listed) j h⟩

private theorem Invocation.shared_exclusive_disjoint {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order)
    (p : Val) (shared : (scope base s order).shared p) (exclusive : (scope base s order).exclusive p) : False := by
  obtain ⟨r, member, inside⟩ := shared
  exact exclusive.elim (fun hit => c.stackFixed r member p ⟨hit, inside⟩) (fun hit => c.tableFixed r member p ⟨hit, inside⟩)

def Invocation.borrowed {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) :
    ScopedInvocation base s order where
  toInvocation := {
    c with
    authority := restrict c.authority (scope base s order)
    codeExec := fun r j h => ⟨(c.codeExec r j h).1, (c.codeExec r j h).2, c.wrapper_shared r j h⟩
    multiplyExec := fun j h => ⟨(c.multiplyExec j h).1, (c.multiplyExec j h).2, c.multiply_shared j h⟩
    readable := fun p h => ⟨(c.readable p h).1, (c.readable p h).2, h⟩
    writable := fun p h => ⟨(c.writable p h).1, (c.writable p h).2, h⟩
  }
  permissions := restrict_scoped _ _
  code r := ⟨fun j h => ⟨(c.codeExec r j h).1, (c.codeExec r j h).2, c.wrapper_shared r j h⟩,
    fun p executable writable => c.shared_exclusive_disjoint p executable.2 writable.2⟩
  multiplyCode := ⟨fun j h => ⟨(c.multiplyExec j h).1, (c.multiplyExec j h).2, c.multiply_shared j h⟩,
    fun p executable writable => c.shared_exclusive_disjoint p executable.2 writable.2⟩

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
