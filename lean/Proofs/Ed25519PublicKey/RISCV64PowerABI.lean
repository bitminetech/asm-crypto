import Proofs.Ed25519PublicKey.RISCV64EncodeStack
import Proofs.Ed25519PublicKey.RISCV64PointReturnABI

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (callerLeave execute execute_keeps_register reservedStack savedBase)

set_option maxRecDepth 8192 in
theorem powerReturned_abi (s : CPU)
    (rounds : ∀ i < 255, PowerRoundGeometry (powerLoop (powerEntered s) i))
    (frame : SavedCallerReturn s (powerCopied s)) : PointCoreABI s (powerReturned s) := by
  have computed : (powerComputed s).reg 2#5 = reservedStack s 64 :=
    (powerLoop_stack (powerEntered s) 255 rounds).trans (powerEntry_stack s)
  have copied : (powerCopied s).reg 2#5 = (powerComputed s).reg 2#5 :=
    execute_keeps_register powerOutputCode (powerComputed s) 2#5 (by decide +kernel)
  have status := powerStatus_frame (powerCopied s)
  have kept : SavedCallerReturn s (powerStatusReady (powerCopied s)) := by
    rcases frame with ⟨aligned, words⟩
    refine ⟨aligned, ?_⟩
    intro i
    let addr := savedBase s + BitVec.ofNat 64 (8 * i.val)
    exact (congrArg (fun mem : Arm64.Memory => mem.read64 addr) status.2).trans (words i)
  have restored : PointCoreABI s (execute powerReturnCode (powerStatusReady (powerCopied s))) :=
    callReturn_abi s (powerStatusReady (powerCopied s)) 64 (status.1.trans (copied.trans computed)) kept
  unfold powerReturned
  exact Eq.mpr (congrArg (PointCoreABI s) (powerReturnWithStatus_serial (powerCopied s))) restored

end Crypto.Ed25519.PublicKey.RISCV64
