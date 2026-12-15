import Proofs.Secp256k1PointMul.Code
import Proofs.Secp256k1PointAdd.RISCVLinked
import Proofs.Secp256k1PointDouble.RISCVLinked
import Proofs.RISCV64.LinkedExecution

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.Linked (Images Replay)
open Crypto.Keccak256 (decodeSequence instructionAt fetchBytes byteLength)
open Crypto.X25519.Invert.RISCV64 (Op)
open PointMulImage.RISCV64

abbrev ChildOp := Crypto.AES128CTR.RISCV64.Op
abbrev childDecode := Crypto.AES128CTR.RISCV64.decodeChunk
abbrev decodeChild (bytes : Array UInt8) := (childDecode bytes).map Op.core

def addBase (base : Addr) := base + BitVec.ofNat 64 addTarget

def doubleBase (base : Addr) := base + BitVec.ofNat 64 doubleTarget

inductive Image where
  | main
  | add (r : PointAdd.RISCV64.Routine)
  | double (r : PointDouble.RISCV64.Routine)

def imagesAt (base : Addr) : Images Image where
  bytes
    | .main => instructions
    | .add r => r.bytes
    | .double r => r.bytes
  address
    | .main => base
    | .add r => r.address (addBase base)
    | .double r => r.address (doubleBase base)
  decoder
    | .main => decodeChunk
    | .add _ | .double _ => decodeChild

private def liftSite (p : Nat × ChildOp) : Nat × Op := (p.1, .core p.2)

private theorem scan_child (bytes : List (Array UInt8)) (limit start : Nat) :
    decodeSequence decodeChild Op.width limit start bytes =
      (decodeSequence childDecode Crypto.AES128CTR.RISCV64.Op.width limit start bytes).map (List.map liftSite) := by
  induction bytes generalizing start with
  | nil => by_cases h : start = limit <;> simp [decodeSequence, decodeChild, h]
  | cons chunk rest ih =>
    cases h : childDecode chunk with
    | none => simp [decodeSequence, decodeChild, h]
    | some op =>
      by_cases width : 0 < op.width ∧ op.width = chunk.size
      · have nonempty : 0 < chunk.size := width.2 ▸ width.1
        simp [decodeSequence, decodeChild, h, guard, bind, pure, Op.width, width, nonempty,
          ih, liftSite, Option.map]
        cases decodeSequence childDecode Crypto.AES128CTR.RISCV64.Op.width limit (start + chunk.size) rest <;> rfl
      · simp [decodeSequence, decodeChild, h, guard, bind, pure, Op.width, width, failure]

private theorem child_site (bytes : List (Array UInt8)) (off : Nat) :
    instructionAt (decodeSequence decodeChild Op.width (byteLength bytes) 0 bytes) off =
      (Crypto.P256.ModAdd.RISCV64.Linked.decodeAt bytes off).map Op.core := by
  unfold Crypto.P256.ModAdd.RISCV64.Linked.decodeAt
  rw [scan_child]
  unfold instructionAt
  cases decodeSequence childDecode Crypto.AES128CTR.RISCV64.Op.width (byteLength bytes) 0 bytes with
  | none => rfl
  | some ops =>
    change ((ops.map liftSite).find? (fun p => p.1 == off)).bind (some ∘ Prod.snd) =
      ((ops.find? (fun p => p.1 == off)).bind (some ∘ Prod.snd)).map Op.core
    rw [List.find?_map]
    change ((ops.find? (fun p => p.1 == off)).map liftSite).bind _ =
      ((ops.find? (fun p => p.1 == off)).bind _).map _
    cases ops.find? (fun p => p.1 == off) <;> rfl

private theorem child_fetch {base : Addr} {r : Image} {bytes : List (Array UInt8)} {p : Addr}
    (known : (imagesAt base).decoder r = decodeChild)
    (size : (imagesAt base).bytes r = bytes)
    (location : (imagesAt base).address r = p)
    {s : CPU} {op : ChildOp} (fetched : Crypto.P256.ModAdd.RISCV64.Linked.fetch bytes p s = some op) :
    (imagesAt base).fetch r s = some (.core op) := by
  have indexed : (imagesAt base).decode r (s.pc - (imagesAt base).address r).toNat =
      (Crypto.P256.ModAdd.RISCV64.Linked.decodeAt bytes (s.pc - p).toNat).map Op.core := by
    unfold Images.decode
    rw [known, size, location, child_site]
  unfold Images.fetch
  rw [indexed, known]
  unfold Crypto.P256.ModAdd.RISCV64.Linked.fetch at fetched
  cases expected : Crypto.P256.ModAdd.RISCV64.Linked.decodeAt bytes (s.pc - p).toNat with
  | none =>
    rw [expected] at fetched
    contradiction
  | some opAt =>
    rw [expected] at fetched
    change (childDecode (fetchBytes (fun addr => UInt8.ofBitVec (s.mem.read8 addr)) s.pc opAt.width)).map Op.core =
      some (.core op)
    exact congrArg (Option.map Op.core) fetched

theorem embed_add {base : Addr} {s t : CPU} {events}
    (path : PointAdd.RISCV64.Native (addBase base) s events t) :
    Replay (imagesAt base) s events t := by
  induction path with
  | nil => exact .nil _
  | @segment r _ _ _ path =>
    induction path with
    | nil => exact .nil _
    | @step before out op remaining fetched rights _ ih =>
      exact Replay.step (images := imagesAt base) (r := Image.add r) (op := Op.core op)
        (child_fetch (base := base) (r := Image.add r) rfl rfl rfl fetched) rights ih
  | append _ _ ihFirst ihLast => exact ihFirst.append ihLast

theorem embed_double {base : Addr} {s t : CPU} {events}
    (path : PointDouble.RISCV64.Native (doubleBase base) s events t) :
    Replay (imagesAt base) s events t := by
  induction path with
  | nil => exact .nil _
  | @segment r _ _ _ path =>
    induction path with
    | nil => exact .nil _
    | @step before out op remaining fetched rights _ ih =>
      exact Replay.step (images := imagesAt base) (r := Image.double r) (op := Op.core op)
        (child_fetch (base := base) (r := Image.double r) rfl rfl rfl fetched) rights ih
  | append _ _ ihFirst ihLast => exact ihFirst.append ihLast

end Crypto.Secp256k1.PointMul.RISCV64
