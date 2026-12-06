import Proofs.Ed25519PublicKey.ARM64PointCalls
import Proofs.X25519Add.ARM64Replay
import Proofs.Curve25519Sub.ARM64Replay
import Proofs.X25519Mul.ARM64Replay
import Proofs.Ed25519Freeze.ARM64Replay

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Poly1305.ARM64 (routineImage Replay)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Mul.ARM64 (StackRead StackWrite scratch)
open Crypto.Ed25519.PublicKey.RISCV64 (FieldOperation)

def fieldImage : FieldOperation → List (Array UInt8)
  | .add => Ed25519PublicKeyImage.ARM64.fe_add
  | .sub => Ed25519PublicKeyImage.ARM64.fe_sub
  | .mul => Ed25519PublicKeyImage.ARM64.fe_mul

def fieldProgram (op : FieldOperation) := routineImage (fieldImage op)

set_option maxRecDepth 8192 in
theorem fieldImages_checked :
    fieldImage .add = Crypto.X25519.Add.arm64Instructions ∧
    fieldImage .sub = Crypto.Curve25519Sub.ARM64.instructions ∧
    fieldImage .mul = Crypto.X25519.Mul.ARM64.instructions ∧
    Ed25519PublicKeyImage.ARM64.fe_freeze = Crypto.Ed25519.Freeze.arm64Instructions := by decide +kernel

def fieldOperations : FieldOperation → List Arm64.Instr
  | .add => Crypto.X25519.Add.ARM64.program
  | .sub => Crypto.Curve25519Sub.ARM64.program
  | .mul => Crypto.X25519.Mul.ARM64.program

structure FieldAccess (op : FieldOperation) (s : Arm64.State) : Prop where
  operands : Crypto.X25519.Add.ARM64.Operands s
  stack : op = .mul → s.spAligned = true ∧ StackRead s.mem (scratch s) ∧ StackWrite s.mem (scratch s)

theorem field_replays (op : FieldOperation) (base : BitVec 64) (s : Arm64.State) (ready : FieldAccess op s)
    (pc : s.pc = base) (live : s.status = .Running) (loaded : (fieldProgram op base).CodeLoaded s.mem) :
    ∃ events, Replay (fieldProgram op base) s (fieldOperations op) events (runDecoded (fieldOperations op) s) := by
  cases op
  · have same : fieldProgram .add base = Crypto.X25519.Add.ARM64.image base :=
      congrArg (fun bytes => routineImage bytes base) fieldImages_checked.1
    rw [same] at loaded ⊢
    exact Crypto.X25519.Add.ARM64.native_trace pc live loaded ready.operands
  · have same : fieldProgram .sub base = Crypto.Curve25519Sub.ARM64.image base :=
      congrArg (fun bytes => routineImage bytes base) fieldImages_checked.2.1
    rw [same] at loaded ⊢
    exact Crypto.Curve25519Sub.ARM64.native_trace pc live loaded ready.operands
  · have same : fieldProgram .mul base = Crypto.X25519.Mul.ARM64.image base :=
      congrArg (fun bytes => routineImage bytes base) fieldImages_checked.2.2.1
    rw [same] at loaded ⊢
    have stack := ready.stack rfl
    exact Crypto.X25519.Mul.ARM64.native_trace pc live loaded ready.operands stack.1 stack.2

end Crypto.Ed25519.PublicKey.ARM64
