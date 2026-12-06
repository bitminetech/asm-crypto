import Models.Ed25519PublicKeyImage
import Models.SHA512SeedImage
import Proofs.X25519Invert.RISCV64SailRetire

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine)
open LeanRV64D (instruction regidx)

inductive NativeOp where
  | core (op : Crypto.X25519.Invert.RISCV64.Op)
  | orImmediate (dst src : Reg) (imm : BitVec 12)
  deriving DecidableEq

def NativeOp.width : NativeOp → Nat
  | .core op => op.width
  | .orImmediate .. => 4

def NativeOp.step : NativeOp → CPU → CPU
  | .core op, s => op.step s
  | .orImmediate dst src imm, s => (s.advance 4).put dst (s.reg src ||| imm.signExtend 64)

def NativeOp.accesses : NativeOp → CPU → List Access
  | .core op, s => op.accesses s
  | .orImmediate .., s => [.fetch s.pc 4]

private def field (word offset width : Nat) : Nat := (word >>> offset) % 2 ^ width
private def reg (word offset : Nat) : Reg := BitVec.ofNat 5 (field word offset 5)

def decodeNative (bytes : Array UInt8) : Option NativeOp := do
  if let some op := Crypto.AES128CTR.RISCV64.decodeChunk bytes then
    return .core (.core op)
  let image : Routine := ⟨0, bytes⟩
  let word ← image.readLittle 0 4
  match word % 128, field word 12 3 with
  | 0x13, 6 => return .orImmediate (reg word 7) (reg word 15) (BitVec.ofNat 12 (field word 20 12))
  | 0x33, 5 =>
    guard (field word 25 7 = 0)
    return .core (.shiftRight (reg word 7) (reg word 15) (reg word 20))
  | _, _ => none

def nativeInstruction (decoded : Nat × instruction) : Option NativeOp :=
  match decoded.2 with
  | .ITYPE (imm, src, dst, .ORI) => some (.orImmediate (index dst) (index src) imm)
  | _ => (Crypto.X25519.Invert.RISCV64.instruction decoded).map .core

theorem or_immediate_retires (m : Machine) (s : CPU) (view : StateAgrees m s)
    (dst src : Reg) (imm : BitVec 12) :
    RetiresTo m 4 (.ITYPE (imm, .Regidx src, .Regidx dst, .ORI))
      ((NativeOp.orImmediate dst src imm).step s) := by
  exact retireGpr_to m s view 4 _ dst _ (run_ITYPE _ s (view.regs.next _) dst src imm .ORI)

set_option maxRecDepth 16384 in
theorem expand_code_supported :
    Ed25519PublicKeyImage.RISCV64.expand.all (fun bytes =>
      (decodeNative bytes).any (fun op => op.width == bytes.size)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem pointMul_code_supported :
    Ed25519PublicKeyImage.RISCV64.point_mul.all (fun bytes =>
      (decodeNative bytes).any (fun op => op.width == bytes.size)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem fieldPow_code_supported :
    Ed25519PublicKeyImage.RISCV64.fe_pow.all (fun bytes =>
      (decodeNative bytes).any (fun op => op.width == bytes.size)) = true := by decide +kernel

end Crypto.Ed25519.PublicKey.RISCV64
