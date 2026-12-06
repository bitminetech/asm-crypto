import Proofs.Ed25519PublicKey.RISCV64BorrowedPublicKey
import Proofs.Ed25519PublicKey.RISCV64BorrowedSHA
import Proofs.Ed25519PublicKey.RISCV64PublicKeyBoundOperands
import Proofs.Ed25519PublicKey.CallerGeometry

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey (reference)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem BorrowedSailTrace.allowed {P : Addr → Prop} {s out events} (trace : BorrowedSailTrace P s events out) :
    PermittedNativeTrace s events out := by
  induction trace with
  | nil => exact .nil _
  | step one rest ih => exact .step _ one.permitted.permitted ih

structure ScheduledPublicKeyResult (s out : CPU) (seed : Vector UInt8 32) : Prop where
  bytes : fieldAt out (s.reg 11#5) = reference seed
  status : out.reg 10#5 = 0#64
  abi : PointCoreABI s out
  shared : ∀ p, (publicKeyScope s).shared p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 8192 in
theorem liftNativeResult {s serial : CPU} {seed : Vector UInt8 32} {events}
    (path : BorrowedSailTrace (publicKeyScope s).protected s events serial)
    (bytes : fieldAt serial (s.reg 11#5) = reference seed) (status : serial.reg 10#5 = 0#64)
    (abi : PointCoreABI s serial)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem) (env : MemorySchedule (publicKeyScope s).protected)
    (m : Machine) (board : ScalarBoard m) (start : StateAgrees m s) :
    ∃ next out, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env 0 m s events next out ∧
      StateAgrees next out ∧ SystemRegistersAgree m next ∧ ScheduledPublicKeyResult s out seed := by
  obtain ⟨next, out, run, state, same, system⟩ := path.schedule env 0 s (BorrowAgreement.refl _ _) m board start
  have equalRegisters (r : Crypto.RISCV64.Reg) : out.reg r = serial.reg r := by
    unfold CPU.reg
    rw [same.registers]
  have output : fieldAt out (s.reg 11#5) = fieldAt serial (s.reg 11#5) :=
    fieldAt_agrees serial out _ (fun j =>
      (same.memory _ (.inr (.inr (caller_region_contains_offset _ geometry.outputValid j.val j.isLt)))).symm)
  have keepsShared (p : Addr) (held : (publicKeyScope s).shared p) : out.mem.cells p = s.mem.cells p := by
    have unwritable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by
      cases h : ((s.mem.perm p).w && !(s.mem.perm p).x)
      · rfl
      · exact (geometry.separates p held (rights.write p h)).elim
    exact (same.memory p (.inl held)).symm.trans (path.allowed.readOnly p unwritable)
  exact ⟨next, out, run, state, system, output.trans bytes, (equalRegisters _).trans status,
    ⟨(equalRegisters _).trans abi.stack, same.pc.symm.trans abi.returns,
      fun i => (equalRegisters _).trans (abi.regs i)⟩, keepsShared⟩

attribute [local irreducible] publicKeyReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_scheduledLocalResult (s : CPU) (seed : Vector UInt8 32)
    (place : PublicKeyPlacement s) (inputs : PublicKeyReadPlacement s seed) (frame : PublicKeyFrameAtReturn s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem) (env : MemorySchedule (publicKeyScope s).protected)
    (m : Machine) (board : ScalarBoard m) (start : StateAgrees m s) :
    ∃ events next out, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env 0 m s events next out ∧
      StateAgrees next out ∧ SystemRegistersAgree m next ∧ ScheduledPublicKeyResult s out seed := by
  obtain ⟨events, path⟩ := publicKey_borrowed place inputs.expand rights
  obtain ⟨next, out, result⟩ := liftNativeResult path
    (publicKeyReturned_referenceFromOperands s seed inputs) (publicKeyReturned_status s)
    (publicKeyReturned_abi s frame) geometry rights env m board start
  exact ⟨events, next, out, result⟩

end Crypto.Ed25519.PublicKey.RISCV64
