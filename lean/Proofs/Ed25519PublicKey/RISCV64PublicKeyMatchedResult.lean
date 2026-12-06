import Proofs.Ed25519PublicKey.RISCV64PublicKeyNativeTrace
import Proofs.Ed25519PublicKey.RISCV64ExpandPublicTrace

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (PublicFlow)

structure PublicKeyTracePlacement (s : CPU) (seed : Vector UInt8 32) where
  path : PublicKeyPlacement s
  read : PublicKeyReadPlacement s seed
  expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s)
  multiplierFrame : SavedCallerReturn (publicKeyMultiplyEntry s) (mulCopied (publicKeyMultiplyEntry s))
  powerFrame : SavedCallerReturn (encodePowerEntry (publicKeyEncodeEntry s)) (powerCopied (encodePowerEntry (publicKeyEncodeEntry s)))
  encodedPC : (publicKeyEncoded s).pc = (publicKeyEncodeEntry s).reg 1#5
  frame : PublicKeyFrameAtReturn s

set_option maxRecDepth 8192 in
theorem publicKey_sailTracePublic_count {s t : CPU} {seedS seedT : Vector UInt8 32}
    (ps : PublicKeyTracePlacement s seedS) (pt : PublicKeyTracePlacement t seedT)
    (rs : ScopedPermissions (publicKeyScope s) s.mem) (rt : ScopedPermissions (publicKeyScope t) t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ es, BorrowedSailTrace (publicKeyScope s).protected s es (publicKeyReturned s) ∧
      BorrowedSailTrace (publicKeyScope t).protected t es (publicKeyReturned t) ∧ es.length ≤ publicKeyInstructionBound := by
  apply publicKey_nativeTraceFromExpansion ps.path pt.path ps.read pt.read rs rt same ps.expanded pt.expanded
    ps.multiplierFrame pt.multiplierFrame ps.powerFrame pt.powerFrame ps.encodedPC pt.encodedPC ps.frame pt.frame
  intro rightsS rightsT called
  have subset : ∀ r : Reg, r ∈ [0, 2, 10, 11] → r ∈ [0, 1, 2, 8, 10, 11] := by decide +kernel
  exact expand_sailTracePublic_count ps.path.expandPath pt.path.expandPath ps.read.expand pt.read.expand rightsS rightsT
    ⟨called.pc, fun r h => called.regs r (subset r h)⟩

set_option maxRecDepth 8192 in
theorem publicKey_sailTracePublic {s t : CPU} {seedS seedT : Vector UInt8 32}
    (ps : PublicKeyTracePlacement s seedS) (pt : PublicKeyTracePlacement t seedT)
    (rs : ScopedPermissions (publicKeyScope s) s.mem) (rt : ScopedPermissions (publicKeyScope t) t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ es, BorrowedSailTrace (publicKeyScope s).protected s es (publicKeyReturned s) ∧
      BorrowedSailTrace (publicKeyScope t).protected t es (publicKeyReturned t) := by
  obtain ⟨es, a, b, _⟩ := publicKey_sailTracePublic_count ps pt rs rt same
  exact ⟨es, a, b⟩

set_option maxRecDepth 8192 in
theorem liftCheckedCaller {s : CPU} {seed : Vector UInt8 32}
    (place : PublicKeyTracePlacement s seed)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem) (env : MemorySchedule (publicKeyScope s).protected)
    (m : Machine) (board : ScalarBoard m) (start : StateAgrees m s) {events}
    (ran : BorrowedSailTrace (publicKeyScope s).protected s events (publicKeyReturned s)) :
    ∃ next out, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env 0 m s events next out ∧
      StateAgrees next out ∧ SystemRegistersAgree m next ∧ ScheduledPublicKeyResult s out seed :=
  liftNativeResult ran (publicKeyReturned_referenceFromOperands s seed place.read) (publicKeyReturned_status s)
    (publicKeyReturned_abi s place.frame) geometry rights env m board start

set_option maxRecDepth 8192 in
theorem publicKey_scheduledMatchedResult {s t : CPU} {seedS seedT : Vector UInt8 32}
    (ps : PublicKeyTracePlacement s seedS) (pt : PublicKeyTracePlacement t seedT)
    (gs : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (gt : CallerGeometry .rvLinux t.pc (t.reg 2#5) (t.reg 10#5) (t.reg 11#5))
    (rs : ScopedPermissions (publicKeyScope s) s.mem) (rt : ScopedPermissions (publicKeyScope t) t.mem)
    (envS : MemorySchedule (publicKeyScope s).protected) (envT : MemorySchedule (publicKeyScope t).protected)
    (m n : Machine) (boardS : ScalarBoard m) (boardT : ScalarBoard n)
    (stateS : StateAgrees m s) (stateT : StateAgrees n t)
    (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ events nextS nextT outS outT,
      (OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses envS 0 m s events nextS outS ∧
        StateAgrees nextS outS ∧ SystemRegistersAgree m nextS ∧ ScheduledPublicKeyResult s outS seedS) ∧
      (OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses envT 0 n t events nextT outT ∧
        StateAgrees nextT outT ∧ SystemRegistersAgree n nextT ∧ ScheduledPublicKeyResult t outT seedT) := by
  obtain ⟨events, ranS, ranT⟩ := publicKey_sailTracePublic ps pt rs rt same
  obtain ⟨nextS, outS, left⟩ := liftCheckedCaller ps gs rs envS m boardS stateS ranS
  obtain ⟨nextT, outT, right⟩ := liftCheckedCaller pt gt rt envT n boardT stateT ranT
  exact ⟨events, nextS, nextT, outS, outT, left, right⟩

end Crypto.Ed25519.PublicKey.RISCV64
