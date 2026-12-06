import Proofs.Ed25519PublicKey.ARM64PublicKeyNativeTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Reference.SHA512Block (Word)

theorem publicKey_scheduledTracePublic {windows : Bool} {base : Word} {s t : Arm64.State}
    (a : PublicKeyTraceInvocation windows base s) (b : PublicKeyTraceInvocation windows base t)
    (geometryS : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (geometryT : CallerGeometry (armProfile windows) base t.sp (t.readReg64 .x0) (t.readReg64 .x1))
    (scopeS : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (scopeT : ScopedPermissions (publicKeyScope windows base t) t.mem)
    (envS : BorrowEnvironment (publicKeyScope windows base s) (fun _ => True))
    (envT : BorrowEnvironment (publicKeyScope windows base t) (fun _ => True))
    (stack : s.sp = t.sp) (src : s.readReg64 .x0 = t.readReg64 .x0)
    (dst : s.readReg64 .x1 = t.readReg64 .x1) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ events outS outT, LinkedSchedule envS 0 s events outS ∧ LinkedSchedule envT 0 t events outT ∧
      CPUProjection (publicKeyReturned windows base s) = CPUProjection outS ∧
      CPUProjection (publicKeyReturned windows base t) = CPUProjection outT ∧
      SameCellsOn (publicKeyScope windows base s).protected (publicKeyReturned windows base s).mem outS.mem ∧
      SameCellsOn (publicKeyScope windows base t).protected (publicKeyReturned windows base t).mem outT.mem ∧
      (∀ p, (publicKeyScope windows base s).shared p → outS.mem.cells p = s.mem.cells p) ∧
      (∀ p, (publicKeyScope windows base t).shared p → outT.mem.cells p = t.mem.cells p) ∧
      (∀ e ∈ events, CallAccess (publicKeyScope windows base s) (observedAccessEvent e)) ∧
      (∀ e ∈ events, CallAccess (publicKeyScope windows base t) (observedAccessEvent e)) := by
  obtain ⟨events, first, second⟩ := publicKey_linkedTracePublic a b stack src dst lr
  obtain ⟨outS, scheduleS, cpuS, cellsS, frameS⟩ := first.scheduledFrame scopeS envS
  obtain ⟨outT, scheduleT, cpuT, cellsT, frameT⟩ := second.scheduledFrame scopeT envT
  exact ⟨events, outS, outT, scheduleS, scheduleT, cpuS, cpuT, cellsS, cellsT,
    fun p held => frameS p (.inl held) (geometryS.separates p held),
    fun p held => frameT p (.inl held) (geometryT.separates p held),
    first.borrowed_accesses scopeS, second.borrowed_accesses scopeT⟩

end Crypto.Ed25519.PublicKey.ARM64
