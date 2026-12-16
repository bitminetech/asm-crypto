import Proofs.KzgFrToBytes.X86Equal

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
namespace Crypto.Kzg.FrToBytes.X86_64.Nested

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.Kzg.FrCanonical.X86_64 (stack locals nestedEntry)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64 (Event ReportedAccess platformState savedReg byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.Keccak256 (byteLength)
open EthLib.Base.ByteOrder (toLE)


variable {base : Val} {parent : BorrowScope}

def CanRead (c : Invocation base) (outer : BorrowScope) :=
  ∀ p, (scope base c.cpu).protected p → outer.protected p
def CanUse (c : Invocation base) (outer : BorrowScope) :=
  ∀ p, (scope base c.cpu).exclusive p → outer.exclusive p

open Crypto.X86_64 (Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open private transport observation_count from Proofs.KzgFrToBytes.X86Equal

def Fixed (c : Invocation base) (es : List Event) :=
  ∃ a b d, Path c a b d ∧ es = events c a b d

theorem public_events {c d : Invocation base} {es fs : List Event}
    (same : SamePublic c d) (x : Fixed c es) (y : Fixed d fs) : es = fs := by
  obtain ⟨_,_,_,a,rfl⟩ := x
  obtain ⟨_,_,_,b,rfl⟩ := y
  exact public_trace same a b

structure Run (c : Invocation base) (env : Environment parent) (tick : Nat) (es : List Event) (out : Cpu) : Prop where
  path : LinkedSchedule (family base) c.serialAuthority env tick c.cpu es out
  result : Result c out
  kept : ∀ p, parent.protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p
  access : ∀ e ∈ es, CallAccess parent (ReportedAccess e.1 e.2.1 e.2.2)
  bound : es.length ≤ stepBound
  fixed : Fixed c es

theorem run (c : Invocation base) (env : Environment parent) (tick : Nat)
    (protect : CanRead c parent) (use : CanUse c parent) :
    ∃ es out, Run c env tick es out := by
  have rights : ScopedAuthority parent c.serialAuthority :=
    ⟨fun p h => protect p (c.serialScope.read p h),fun p h => use p (c.serialScope.write p h),
     fun p h => protect p (c.serialScope.exec p h)⟩
  obtain ⟨a, b, d, path⟩ := c.native_path
  have own (r : Image) (j : Nat) (within : j < byteLength r.bytes) :
      (scope base c.cpu).protected (r.address base + BitVec.ofNat 64 j) :=
    .inl (.inl ⟨r, caller_region_contains_offset _ (c.imageValid r) j within⟩)
  obtain ⟨m, execution, same⟩ := path.linked.scheduled env rights (fun r j h => protect _ (own r j h)) tick c.cpu.mem (fun _ _ => rfl)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at execution
  have bound : (events c a b d).length ≤ stepBound := by
    simp only [events, List.length_append, List.length_singleton, observation_count, path.child.wrapper.event_count,
      path.child.inner.event_count, path.child.tail.event_count, stepBound, Crypto.Kzg.FrCanonical.X86_64.stepBound, Nat.le_refl]
  refine ⟨_,_,execution,transport path (fun p h => same p (protect p h)),
    ?_,path.linked.borrowed_accesses rights,bound,⟨a,b,d,path,rfl⟩⟩
  intro p hp off
  exact (same p hp).trans (path.linked.keeps_unwritable p (fun writes => off (c.serialScope.write p writes)))

end Crypto.Kzg.FrToBytes.X86_64.Nested
