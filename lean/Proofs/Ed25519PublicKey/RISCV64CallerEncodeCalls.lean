import Proofs.Ed25519PublicKey.RISCV64CallerPower
import Proofs.Ed25519PublicKey.RISCV64EncodeSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

inductive EncodeCallKind where
  | power | xProduct | yProduct | xFreeze | yFreeze

def EncodeCallKind.start : EncodeCallKind → Nat
  | .power => 16
  | .xProduct => 21
  | .yProduct => 25
  | .xFreeze => 29
  | .yFreeze => 32

def EncodeCallKind.count : EncodeCallKind → Nat
  | .power => 5
  | .xProduct | .yProduct => 4
  | .xFreeze | .yFreeze => 3

def EncodeCallKind.offset : EncodeCallKind → Nat
  | .power => 32
  | .xProduct => 50
  | .yProduct => 60
  | .xFreeze => 72
  | .yFreeze => 80

def EncodeCallKind.width : EncodeCallKind → Nat
  | .power => 18
  | .xProduct => 10
  | .yProduct => 12
  | .xFreeze | .yFreeze => 8

def EncodeCallKind.target : EncodeCallKind → Nat
  | .power => 784
  | .xProduct | .yProduct => 1152
  | .xFreeze | .yFreeze => 960

def EncodeCallKind.program : EncodeCallKind → List Op
  | .power => encodePowerCall
  | .xProduct => encodeXCall
  | .yProduct => encodeYCall
  | .xFreeze => encodeFreezeXCall
  | .yFreeze => encodeFreezeYCall

def EncodeCallKind.image (k : EncodeCallKind) : List (Array UInt8) :=
  (encodeInstructions.drop k.start).take k.count

def EncodeCallKind.destination (k : EncodeCallKind) (s : CPU) : Addr :=
  match k with
  | .power => s.reg 9#5 + 64#64
  | .xProduct | .xFreeze => s.reg 2#5 + 32#64
  | .yProduct | .yFreeze => s.reg 2#5 + 64#64

def EncodeCallKind.left (k : EncodeCallKind) (s : CPU) : Addr :=
  match k with
  | .power => s.pc + 2168#64
  | .xProduct => s.reg 9#5
  | .yProduct => s.reg 9#5 + 32#64
  | .xFreeze | .yFreeze => k.destination s

def EncodeCallKind.right (k : EncodeCallKind) (s : CPU) : Addr :=
  match k with
  | .power => s.reg 2#5
  | .xProduct | .yProduct => s.reg 2#5
  | .xFreeze | .yFreeze => s.reg 12#5

structure EncodeCallArgs (k : EncodeCallKind) (s out : CPU) : Prop where
  pc : out.pc = s.pc + BitVec.ofNat 64 (k.target - k.offset)
  link : out.reg 1#5 = s.pc + BitVec.ofNat 64 k.width
  stack : out.reg 2#5 = s.reg 2#5
  destination : out.reg 10#5 = k.destination s
  left : out.reg 11#5 = k.left s
  right : out.reg 12#5 = k.right s
  output : out.reg 8#5 = s.reg 8#5
  source : out.reg 9#5 = s.reg 9#5
  memory : out.mem = s.mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem encodeCall_args (k : EncodeCallKind) (s : CPU) :
    EncodeCallArgs k s (execute k.program s) := by
  cases k <;> constructor <;>
    simp (config := {decide := true}) [EncodeCallKind.program, EncodeCallKind.width, EncodeCallKind.target,
      EncodeCallKind.offset, EncodeCallKind.destination, EncodeCallKind.left, EncodeCallKind.right,
      encodePowerCall, encodeXCall, encodeYCall, encodeFreezeXCall, encodeFreezeYCall, execute, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

private theorem encodeNoData (k : EncodeCallKind) (s : CPU) : dataEvents k.program s = [] := by cases k <;> rfl

private theorem encodeImageParts (k : EncodeCallKind) :
    encodeInstructions.take k.start ++ k.image ++ encodeInstructions.drop (k.start + k.count) =
      encodeInstructions := by cases k <;> decide +kernel

set_option maxRecDepth 8192 in
theorem encodeCall_fromText {base : Addr} {s : CPU} (k : EncodeCallKind)
    (text : CallerText encodeInstructions base 158 s)
    (pc : s.pc = base + BitVec.ofNat 64 k.offset) (even : base.toNat % 2 = 0) :
    SegmentAccess k.image k.program s (execute k.program s) := by
  have bytelength : Crypto.Keccak256.byteLength (encodeInstructions.take k.start) = k.offset := by
    cases k <;> decide +kernel
  have site : s.pc = base + BitVec.ofNat 64 (Crypto.Keccak256.byteLength (encodeInstructions.take k.start)) := by
    rw [bytelength]
    exact pc
  have aligned : s.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven base k.offset even (by cases k <;> decide)
  exact segmentFromLoadedText base (encodeInstructions.take k.start) k.image
    (encodeInstructions.drop (k.start + k.count)) k.program site aligned
    (by rw [encodeImageParts]; exact text.loaded) 158 text.ram text.exec
    (by cases k <;> decide +kernel) (by cases k <;> unfold ChunkPacked <;> decide +kernel)
    (fun a h => by rw [encodeNoData] at h; exact False.elim (List.not_mem_nil h))
    (fun a h => by rw [encodeNoData] at h; exact False.elim (List.not_mem_nil h))

end Crypto.Ed25519.PublicKey.RISCV64
