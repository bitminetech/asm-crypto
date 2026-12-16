import Proofs.KzgFft.X86Equal

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.Fft.X86_64.Nested
open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)

variable {base : Val} {parent : BorrowScope}

def CanRead (c : Caller base) (outer : BorrowScope) := ∀ p, c.ctx.scope.protected p → outer.protected p
def CanUse (c : Caller base) (outer : BorrowScope) := ∀ p, c.ctx.scope.exclusive p → outer.exclusive p

structure Run (c : Caller base) (env : Environment parent) (tick : Nat) (events : List Event) (out : Cpu) : Prop where
  path : Schedule c.ctx.adx c.ctx.base c.ctx.auth env tick c.ctx.entry events out
  result : CallerResult c out
  access : ∀ e ∈ events, CallAccess parent (ReportedAccess e.1 e.2.1 e.2.2)
  kept : ∀ p, parent.protected p → ¬c.ctx.scope.exclusive p →
    out.mem.read p = c.ctx.entry.mem.read p

theorem run (c : Caller base) (env : Environment parent) (tick : Nat)
    (protect : CanRead c parent) (use : CanUse c parent)
    {s : Cpu} {es : List Event}
    (path : c.ctx.Path c.ctx.entry es s) (result : Result c.ctx s) :
    ∃ out, Run c env tick es out := by
  have rights : ScopedAuthority parent c.ctx.auth :=
    ⟨fun p w => protect p (c.rights.read p w),fun p w => use p (c.rights.write p w),
      fun p w => protect p (c.rights.exec p w)⟩
  have scopeCode : CodeHeld c.ctx.adx c.ctx.base parent :=
    ⟨fun j h => protect _ (c.ctx.held.main j h),fun j h => protect _ (c.ctx.held.reversal j h),
      fun j h => protect _ (c.ctx.held.mul j h),fun j h => protect _ (c.ctx.held.add j h),
      fun j h => protect _ (c.ctx.held.sub j h)⟩
  obtain ⟨m,walk,held⟩ := path.scheduled env rights scopeCode tick c.ctx.entry.mem (fun _ _ => rfl)
  have initial : ({c.ctx.entry with mem := c.ctx.entry.mem} : Cpu) = c.ctx.entry := by
    generalize c.ctx.entry = x
    cases x; rfl
  rw [initial] at walk
  have frozen p (outside : ¬ c.ctx.scope.exclusive p) :=
    path.keeps_unwritable p (fun w => outside (c.rights.write p w))
  exact ⟨_,walk,⟨Result.restore c.ctx s m result
    (fun p hp => (held p (protect p (.inr (.inr hp)))).symm) c.resources.ready.layout.valid,
    path.keeps_platform,fun p hp off => (held p (protect p hp)).trans (frozen p off)⟩,path.borrowed_accesses rights,
    fun p hp off => (held p hp).trans (frozen p off)⟩

end Crypto.Kzg.Fft.X86_64.Nested
