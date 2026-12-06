import Proofs.Ed25519PublicKey.ARM64PublicKeyScheduledTrace
import Proofs.Ed25519PublicKey.ARM64CallerExpandFrame

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.Ed25519.PublicKey (CallerGeometry linkedTwiceCoefficient reference)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Reference.SHA512Block (Word)

theorem publicKey_scheduledResultTracePublic {windows : Bool} {base : Word} {s t : Arm64.State}
    {seedS seedT : Vector UInt8 32}
    (a : PublicKeyTraceInvocation windows base s) (b : PublicKeyTraceInvocation windows base t)
    (referenceS : PublicKeyReferencePlacement windows base s seedS)
    (referenceT : PublicKeyReferencePlacement windows base t seedT)
    (geometryS : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (geometryT : CallerGeometry (armProfile windows) base t.sp (t.readReg64 .x0) (t.readReg64 .x1))
    (scopeS : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (scopeT : ScopedPermissions (publicKeyScope windows base t) t.mem)
    (envS : BorrowEnvironment (publicKeyScope windows base s) (fun _ => True))
    (envT : BorrowEnvironment (publicKeyScope windows base t) (fun _ => True))
    (stack : s.sp = t.sp) (src : s.readReg64 .x0 = t.readReg64 .x0)
    (dst : s.readReg64 .x1 = t.readReg64 .x1) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ events outS outT, LinkedSchedule envS 0 s events outS ∧ LinkedSchedule envT 0 t events outT ∧
      fieldAt outS (s.readReg64 .x1) = reference seedS ∧ fieldAt outT (t.readReg64 .x1) = reference seedT ∧
      PublicKeyABI s outS ∧ PublicKeyABI t outT ∧
      (∀ p, (publicKeyScope windows base s).shared p → outS.mem.cells p = s.mem.cells p) ∧
      (∀ p, (publicKeyScope windows base t).shared p → outT.mem.cells p = t.mem.cells p) ∧
      (∀ e ∈ events, CallAccess (publicKeyScope windows base s) (observedAccessEvent e)) ∧
      (∀ e ∈ events, CallAccess (publicKeyScope windows base t) (observedAccessEvent e)) := by
  obtain ⟨_, rs, abiS⟩ := publicKey_localResult a.native referenceS
  obtain ⟨_, rt, abiT⟩ := publicKey_localResult b.native referenceT
  obtain ⟨events, outS, outT, schedS, schedT, cpuS, cpuT, memS, memT, frameS, frameT, accessS, accessT⟩ :=
    publicKey_scheduledTracePublic a b geometryS geometryT scopeS scopeT envS envT stack src dst lr
  exact ⟨events, outS, outT, schedS, schedT, (output_agrees geometryS.outputValid memS).trans rs,
    (output_agrees geometryT.outputValid memT).trans rt, abi_agrees abiS cpuS, abi_agrees abiT cpuT,
    frameS, frameT, accessS, accessT⟩

structure PublicKeyStaticInputs (windows : Bool) (base : Word) (s : Arm64.State) (seed : Vector UInt8 32) : Prop where
  seedBytes : CallerSeedLoaded s seed
  initialHash : InitHashLoaded windows base s
  readSeed : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  readBase : ∀ (i k : Fin 4), s.mem.canRead
    (base + 6160#64 + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * k.val)) 8 = true
  basePoint : BasePointLoaded s (base + 6160#64)
  coefficient : fieldAt s (base + 5928#64) = linkedTwiceCoefficient
  geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1)
  aligned : s.spAligned = true
  readStack : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true
  stableStack : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false
  writeStack : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
    ((s.mem.perm p).w && !(s.mem.perm p).x) = true

private theorem publicKey_traceInputFromStatic {windows : Bool} {base : Word} {s : Arm64.State}
    {seed : Vector UInt8 32} (path : PublicKeyPlacement windows base s)
    (a : PublicKeyStaticInputs windows base s seed)
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem) :
    PublicKeyReferencePlacement windows base s seed ∧ PublicKeyTraceInvocation windows base s :=
  publicKey_bindTraceFromCaller path a.seedBytes a.initialHash a.readSeed a.readBase a.basePoint a.coefficient a.geometry
    a.aligned a.readStack a.stableStack a.writeStack scope

theorem publicKey_scheduledTraceFromCaller {windows : Bool} {base : Word} {s t : Arm64.State}
    {seedS seedT : Vector UInt8 32}
    (nativeS : PublicKeyPlacement windows base s) (nativeT : PublicKeyPlacement windows base t)
    (a : PublicKeyStaticInputs windows base s seedS) (b : PublicKeyStaticInputs windows base t seedT)
    (scopeS : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (scopeT : ScopedPermissions (publicKeyScope windows base t) t.mem)
    (envS : BorrowEnvironment (publicKeyScope windows base s) (fun _ => True))
    (envT : BorrowEnvironment (publicKeyScope windows base t) (fun _ => True))
    (stack : s.sp = t.sp) (src : s.readReg64 .x0 = t.readReg64 .x0)
    (dst : s.readReg64 .x1 = t.readReg64 .x1) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ events outS outT, LinkedSchedule envS 0 s events outS ∧ LinkedSchedule envT 0 t events outT ∧
      fieldAt outS (s.readReg64 .x1) = reference seedS ∧ fieldAt outT (t.readReg64 .x1) = reference seedT ∧
      PublicKeyABI s outS ∧ PublicKeyABI t outT ∧
      (∀ p, (publicKeyScope windows base s).shared p → outS.mem.cells p = s.mem.cells p) ∧
      (∀ p, (publicKeyScope windows base t).shared p → outT.mem.cells p = t.mem.cells p) ∧
      (∀ e ∈ events, CallAccess (publicKeyScope windows base s) (observedAccessEvent e)) ∧
      (∀ e ∈ events, CallAccess (publicKeyScope windows base t) (observedAccessEvent e)) := by
  have first := publicKey_traceInputFromStatic nativeS a scopeS
  have second := publicKey_traceInputFromStatic nativeT b scopeT
  exact publicKey_scheduledResultTracePublic first.2 second.2 first.1 second.1 a.geometry b.geometry
    scopeS scopeT envS envT stack src dst lr

end Crypto.Ed25519.PublicKey.ARM64
