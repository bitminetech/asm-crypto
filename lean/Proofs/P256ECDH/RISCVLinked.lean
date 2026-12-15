import Proofs.P256PointLoad.RISCVEqual
import Proofs.P256ECDH.Code
import Proofs.P256PointMul.RISCVLinked
import Proofs.P256PointAffine.RISCVLinked

namespace Crypto.P256.ECDH.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.Linked (Images Loaded Replay)

def mulBase (base : Addr) := base + BitVec.ofNat 64 ECDHImage.RISCV64.mulTarget
def loadBase (base : Addr) := base + BitVec.ofNat 64 ECDHImage.RISCV64.loadTarget
def affineBase (base : Addr) := base + BitVec.ofNat 64 ECDHImage.RISCV64.affineTarget

inductive Image where
  | main
  | multiply (child : PointMul.RISCV64.Image)
  | load (child : PointLoad.RISCV64.Image)
  | affine (child : PointAffine.RISCV64.Image)

def imagesAt (base : Addr) : Images Image where
  bytes
    | .main => ECDHImage.RISCV64.instructions
    | .multiply child => (PointMul.RISCV64.imagesAt (mulBase base)).bytes child
    | .load child => child.bytes
    | .affine child => (PointAffine.RISCV64.imagesAt (affineBase base)).bytes child
  address
    | .main => base
    | .multiply child => (PointMul.RISCV64.imagesAt (mulBase base)).address child
    | .load child => child.address (loadBase base)
    | .affine child => (PointAffine.RISCV64.imagesAt (affineBase base)).address child
  decoder
    | .main => decodeChunk
    | .multiply child => (PointMul.RISCV64.imagesAt (mulBase base)).decoder child
    | .load _ => PointMul.RISCV64.decodeChild
    | .affine child => (PointAffine.RISCV64.imagesAt (affineBase base)).decoder child

open Crypto.Keccak256 (decodeSequence instructionAt fetchBytes byteLength)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.P256.PointMul.RISCV64 (ChildOp childDecode decodeChild)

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

theorem embed_load {base : Addr} {s t : CPU} {events}
    (path : PointLoad.RISCV64.FullPath (loadBase base) s events t) :
    Replay (imagesAt base) s events t := by
  induction path with
  | empty => exact .nil _
  | @segment r _ _ _ path =>
    induction path with
    | nil => exact .nil _
    | @step before out op remaining fetched rights _ ih =>
      exact Replay.step (images := imagesAt base) (r := Image.load r) (op := Op.core op)
        (child_fetch (base := base) (r := Image.load r) rfl rfl rfl fetched) rights ih
  | append _ _ ihFirst ihLast => exact ihFirst.append ihLast

theorem Loaded.restrict_mul {base : Addr} {s : CPU} (code : Loaded (imagesAt base) s.mem) :
    Loaded (PointMul.RISCV64.imagesAt (mulBase base)) s.mem :=
  ⟨fun child => code.bytes (.multiply child), fun child => code.readOnly (.multiply child)⟩

theorem Loaded.restrict_affine {base : Addr} {s : CPU} (code : Loaded (imagesAt base) s.mem) :
    Loaded (PointAffine.RISCV64.imagesAt (affineBase base)) s.mem :=
  ⟨fun child => code.bytes (.affine child), fun child => code.readOnly (.affine child)⟩

theorem embed_mul {base : Addr} {s t : CPU} {events}
    (run : Replay (PointMul.RISCV64.imagesAt (mulBase base)) s events t) :
    Replay (imagesAt base) s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op tail fetched grants later ih =>
    exact Replay.step (images := imagesAt base) (r := .multiply image) fetched grants ih

theorem embed_affine {base : Addr} {s t : CPU} {events}
    (run : Replay (PointAffine.RISCV64.imagesAt (affineBase base)) s events t) :
    Replay (imagesAt base) s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op tail fetched grants later ih =>
    exact Replay.step (images := imagesAt base) (r := .affine image) fetched grants ih

end Crypto.P256.ECDH.RISCV64
