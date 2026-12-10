import Proofs.BlsG1Mul.NativeLayout
import Proofs.BlsG1Add.RISCVStandardLinked
import Proofs.BlsG1Double.RISCVStandardLinked
import Proofs.RISCV64.LinkedExecution

namespace Crypto.BlsG1Mul.Standard.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.Linked (Images Replay)
open Crypto.Keccak256 (decodeSequence instructionAt fetchBytes byteLength)
open Crypto.X25519.Invert.RISCV64 (Op)

abbrev ChildOp := Crypto.AES128CTR.RISCV64.Op
abbrev childDecode := Crypto.AES128CTR.RISCV64.decodeChunk
abbrev decodeChild (bytes : Array UInt8) := (childDecode bytes).map Op.core

def addBase (base : Addr) := base + BitVec.ofInt 64 Crypto.BlsG1MulProfileImage.riscvAddDelta
def doubleBase (base : Addr) := base + BitVec.ofInt 64 Crypto.BlsG1MulProfileImage.riscvDoubleDelta

inductive Image where
  | main
  | add (r : Crypto.BlsG1Add.Standard.RISCV64.Image)
  | double (r : Crypto.BlsG1Double.Standard.RISCV64.Image)

def imagesAt (entry : CPU) : Images Image where
  bytes
    | .main => Crypto.BlsG1MulProfileImage.riscvInstructions
    | .add r => r.bytes
    | .double r => r.bytes
  address
    | .main => entry.pc
    | .add r => r.addr { entry with pc := addBase entry.pc }
    | .double r => r.addr { entry with pc := doubleBase entry.pc }
  decoder
    | .main => Crypto.P256.PointMul.RISCV64.decodeChunk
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

private theorem child_fetch {base : CPU} {r : Image} {bytes : List (Array UInt8)} {p : Addr}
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

theorem embed_add {entry childStart curr out : CPU} {events}
    (start : childStart.pc = addBase entry.pc)
    (path : Crypto.BlsG1Add.Standard.RISCV64.Path childStart curr events out) :
    Replay (imagesAt entry) curr events out := by
  induction path with
  | nil => exact .nil _
  | @segment before middle final e es image segment tail ih =>
    have addr : image.addr childStart =
        (imagesAt entry).address (.add image) := by cases image <;> simp [imagesAt, Crypto.BlsG1Add.Standard.RISCV64.Image.addr, start]
    have one : Replay (imagesAt entry) before e middle := by
      induction segment with
      | nil => exact .nil _
      | @step before out op remaining fetched rights rest subih =>
        exact Replay.step (images := imagesAt entry) (r := Image.add image) (op := Op.core op)
          (child_fetch (base := entry) (r := Image.add image) rfl rfl addr.symm fetched) rights (subih tail ih)
    exact one.append ih


theorem embed_double {entry childStart curr out : CPU} {events}
    (start : childStart.pc = doubleBase entry.pc)
    (path : Crypto.BlsG1Double.Standard.RISCV64.Path childStart curr events out) :
    Replay (imagesAt entry) curr events out := by
  induction path with
  | nil => exact .nil _
  | @segment before middle final e es image segment tail ih =>
    have addr : image.addr childStart =
        (imagesAt entry).address (.double image) := by cases image <;> simp [imagesAt, Crypto.BlsG1Double.Standard.RISCV64.Image.addr, start]
    have one : Replay (imagesAt entry) before e middle := by
      induction segment with
      | nil => exact .nil _
      | @step before out op remaining fetched rights rest subih =>
        exact Replay.step (images := imagesAt entry) (r := Image.double image) (op := Op.core op)
          (child_fetch (base := entry) (r := Image.double image) rfl rfl addr.symm fetched) rights (subih tail ih)
    exact one.append ih

#print axioms embed_add
#print axioms embed_double
end Crypto.BlsG1Mul.Standard.RISCV64
