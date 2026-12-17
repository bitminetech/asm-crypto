import Proofs.KzgG1Fft.RISCVLocal

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Images Replay)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength fetchBytes)

def embedScalar (op : Crypto.Poly1305.RISCV64.Op) : Op := .core (.core op)
private def readCode (m : Crypto.RISCV64.Memory) (p : Addr) : UInt8 := UInt8.ofBitVec (m.read8 p)

inductive Piece where
  | parent
  | reversal
  | scalar
  | field
  | negative
  | fp
  | group (r : Crypto.BlsG1Mul.Standard.RISCV64.Image)

def groupEntry (s : CPU) : CPU := { s with pc := receiver s.pc .mul }

def images (s : CPU) : Images Piece where
  bytes
    | .parent => Image.riscvInstructions
    | .reversal => Crypto.KzgBitReversal.riscvInstructions
    | .scalar => Crypto.Kzg.FrCanonical.riscvInstructions
    | .field => Crypto.Kzg.FrMul.riscvInstructions
    | .negative => Crypto.BlsG1Neg.RISCV64Actual.image
    | .fp => Crypto.BlsG1Neg.RISCV64Actual.fpCode
    | .group r => (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt (groupEntry s)).bytes r
  address
    | .parent => s.pc
    | .reversal => reversalBase s.pc
    | .scalar => receiver s.pc .canonical
    | .field => Crypto.Kzg.FrCanonical.RISCV64.multiplyBase (receiver s.pc .canonical)
    | .negative => receiver s.pc .neg
    | .fp => Crypto.BlsG1Neg.RISCV64Actual.calleeBase (receiver s.pc .neg)
    | .group r => (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt (groupEntry s)).address r
  decoder
    | .parent => Crypto.P256.PointMul.RISCV64.decodeChunk
    | .group r => (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt (groupEntry s)).decoder r
    | _ => fun b => (Crypto.Poly1305.RISCV64.decodeChunk b).map embedScalar

variable {base s t : CPU} {events : List (List Access)}

private theorem map_scan {A : Type} (decodeA : Array UInt8 → Option A) (width : A → Nat) (lift : A → Op)
    (widthEq : ∀ op, (lift op).width = width op) (limit offset : Nat) (bytes : List (Array UInt8)) :
    decodeSequence (fun bytes => (decodeA bytes).map lift) Op.width limit offset bytes =
      (decodeSequence decodeA width limit offset bytes).map (List.map (fun item => (item.1, lift item.2))) := by
  induction bytes generalizing offset with
  | nil => by_cases h : offset = limit <;> simp [decodeSequence, h]
  | cons bytes rest ih =>
    cases parsed : decodeA bytes with
    | none => simp [decodeSequence, parsed, Bind.bind, Option.bind]
    | some op =>
      simp only [decodeSequence, parsed, Option.map_some]
      change (_root_.guard (0 < (lift op).width ∧ (lift op).width = bytes.size) : Option Unit).bind _ =
        _
      rw [widthEq]
      change Option.bind _ _ = (Option.bind (_root_.guard (0 < width op ∧ width op = bytes.size)) _).map _
      cases checked : (_root_.guard (0 < width op ∧ width op = bytes.size) : Option Unit) with
      | none => rfl
      | some u =>
        simp only [Option.bind_some]
        rw [ih]
        cases decodeSequence decodeA width limit (offset + width op) rest <;> rfl

private theorem map_offset {A : Type} (decodeA : Array UInt8 → Option A) (width : A → Nat) (lift : A → Op)
    (widthEq : ∀ a, (lift a).width = width a) (limit off : Nat) (bytes : List (Array UInt8)) :
    instructionAt (decodeSequence (fun bytes => (decodeA bytes).map lift) Op.width limit 0 bytes) off =
      (instructionAt (decodeSequence decodeA width limit 0 bytes) off).map lift := by
  rw [map_scan decodeA width lift widthEq]
  cases h : decodeSequence decodeA width limit 0 bytes with
  | none => rfl
  | some items =>
    change ((items.map (fun item => (item.1, lift item.2))).find? (fun item => item.1 == off)).bind
      (fun item => some item.2) = ((items.find? (fun item => item.1 == off)).bind
      (fun item => some item.2)).map lift
    rw [List.find?_map]
    change ((items.find? (fun item => item.1 == off)).map (fun item => (item.1, lift item.2))).bind _ = _
    cases items.find? (fun item => item.1 == off) <;> rfl

theorem embed_scalar {r : Piece} {ops : List Crypto.Poly1305.RISCV64.Op}
    (dec : (images base).decoder r = fun b => (Crypto.Poly1305.RISCV64.decodeChunk b).map embedScalar)
    (path : Crypto.Poly1305.RISCV64.Replay ((images base).bytes r) ((images base).address r) s ops events t) :
    Replay (images base) s events t := by
  induction path with
  | nil => exact .nil _
  | @step s t op ops events fetched grants tail ih =>
    have decoded (off : Nat) : (images base).decode r off =
        (Crypto.Poly1305.RISCV64.decodeAt ((images base).bytes r) off).map embedScalar := by
      unfold Images.decode Crypto.Poly1305.RISCV64.decodeAt Crypto.Poly1305.RISCV64.decoded
      rw [dec]
      apply map_offset
      intro
      rfl
    have fetch : (images base).fetch r s = some (embedScalar op) := by
      unfold Images.fetch
      rw [decoded,dec]
      unfold Crypto.Poly1305.RISCV64.fetch at fetched
      cases h : Crypto.Poly1305.RISCV64.decodeAt ((images base).bytes r)
          (s.pc - (images base).address r).toNat with
      | none => simp only [h,Bind.bind,Option.bind_none] at fetched; contradiction
      | some q =>
        simp only [h,Option.map_some,Option.bind_some,Bind.bind] at fetched ⊢
        change (Crypto.Poly1305.RISCV64.decodeChunk (fetchBytes (readCode s.mem) s.pc q.width)).map embedScalar = _
        change Crypto.Poly1305.RISCV64.decodeChunk (fetchBytes (readCode s.mem) s.pc q.width) = some op at fetched
        rw [fetched]
        rfl
    exact .step fetch grants ih


theorem embed_parent (p : Replay (imagesAt base.pc) s events t) : Replay (images base) s events t := by
  induction p with
  | nil => exact .nil _
  | @step s t r op _ f g _ ih => exact Replay.step (images := images base) (r := Piece.parent) (op := op) f g ih

theorem embed_group (p : Replay (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt (groupEntry base)) s events t) :
    Replay (images base) s events t := by
  induction p with
  | nil => exact .nil _
  | @step s t r op _ f g _ ih => exact Replay.step (images := images base) (r := Piece.group r) (op := op) f g ih

theorem group_add (s : CPU) :
    receiver s.pc .sum = Crypto.BlsG1Mul.Standard.RISCV64.addBase (groupEntry s).pc := by
  change s.pc + BitVec.ofInt 64 (-33888) = s.pc + BitVec.ofInt 64 (-32112) + BitVec.ofInt 64 (-1776)
  rw [BitVec.add_assoc]
  rfl

theorem Walk.linked (p : Walk base.pc s events t) : Replay (images base) s events t := by
  induction p with
  | main p => exact embed_parent p
  | reversal p => exact embed_scalar (r := .reversal) rfl p
  | scalar p => exact embed_scalar (r := .scalar) rfl p
  | field p => exact embed_scalar (r := .field) rfl p
  | neg p => exact embed_scalar (r := .negative) rfl p
  | fp p => exact embed_scalar (r := .fp) rfl p
  | add pc p => exact embed_group (Crypto.BlsG1Mul.Standard.RISCV64.embed_add (pc.trans (group_add base)) p)
  | @mul s t es pc p =>
    rw [Crypto.BlsG1Mul.Standard.RISCV64.images_public s (groupEntry base) pc] at p
    exact embed_group p
  | append _ _ x y => exact x.append y

#print axioms Walk.linked
end Crypto.Kzg.G1Fft.RISCV64
