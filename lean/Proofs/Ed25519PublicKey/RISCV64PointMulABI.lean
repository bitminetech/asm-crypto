import Proofs.Ed25519PublicKey.RISCV64PointMulEntryView
import Proofs.Ed25519PublicKey.RISCV64PointMulReference
import Proofs.Ed25519PublicKey.RISCV64PointMulRegisters
import Proofs.Ed25519PublicKey.RISCV64PointMulSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey (ExtendedPoint scalarMul)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem pointMulReturned_point (s : CPU) (base : ExtendedPoint) (scalar : Nat)
    (view : SnapshotDisjoint (mulEntryPointers s) 12#5 256)
    (ready : PointMulReferenceInput (pointMulEntry s) base scalar)
    (output : PointOutputDisjoint (mulComputed s)) :
    (pointAt (mulReturned s) (s.reg 10#5)).point = scalarMul base 256 scalar := by
  have start := pointMulEntry_initial s view
  have truth := mulLoop_result (pointMulEntry s) base scalar ready
  have kept := mulLoop_keeps (pointMulEntry s) 8#5 (.inl rfl) 256 (fun i bound => ready.round i bound)
  have address : (mulComputed s).reg 8#5 = s.reg 10#5 := kept.trans start.destination
  have copied := pointOutput_reference (mulComputed s) output
  rw [address] at copied
  have stored : pointAt (mulCopied s) (s.reg 10#5) = pointAt (mulComputed s) ((mulComputed s).reg 2#5) := copied
  have memory : (mulReturned s).mem = (mulCopied s).mem := caller_return_memory 384 (mulCopied s)
  have returned := pointAt_agrees (mulCopied s) (mulReturned s) (s.reg 10#5)
    (fun j => congrArg (fun m : Arm64.Memory => m.cells (s.reg 10#5 + BitVec.ofNat 64 j.val)) memory)
  exact (congrArg Crypto.Ed25519.PublicKey.PointWords.point (returned.trans stored)).trans truth

end Crypto.Ed25519.PublicKey.RISCV64
