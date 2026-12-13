import Proofs.Ed25519Verify.RISCV64AddAdmission
import Proofs.Ed25519Verify.RISCV64SubPair
import Proofs.Ed25519Verify.RISCV64EncodePair
import Proofs.Ed25519Verify.RISCV64InvalidKey
import Proofs.Ed25519Verify.ChildComposition

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (MultiplierText EncoderText)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.PublicKey (basePointBytes)
open Crypto.Ed25519.PointDecode.RISCV64 (inputArea)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Ed25519.ScalarReduce.RISCV64 (Text poolRegion)
open Crypto.Reference.Ed25519VerifyRFC (reference Result)

def signatureArea (root : CPU) : Region := ⟨root.reg 12#5, 64⟩
def basePointArea (base : Addr) : Region := ⟨base + 0x17b0#64, 128⟩

structure Linked (base : Addr) (scope : BorrowScope) (root : CPU) (text : Region) where
  hash : Hash.Text base root
  hashWrapper : ∀ p, (Crypto.Ed25519.Hash.RISCV64.wrapperRegion (base + 0x280#64)).Contains p → text.Contains p
  hashSHA : ∀ p, (Crypto.Ed25519.Hash.RISCV64.shaRegion (base + 0x280#64)).Contains p → text.Contains p
  count : ReadArea scope root (Hash.countArea base)
  countInside : ∀ p, (Hash.countArea base).Contains p → text.Contains p
  countRead : root.mem.canRead (Hash.countArea base).base 8 = true
  countValue : root.mem.read64 (Hash.countArea base).base = 64#64
  reduce : ∀ t : Text, CallerText t.bytes (t.address (Reduce.reduceBase base))
    (t.region (Reduce.reduceBase base)).bytes root
  reduceInside : ∀ (t : Text) p, (t.region (Reduce.reduceBase base)).Contains p → text.Contains p
  pool : ReadArea scope root (poolRegion (Reduce.reduceBase base))
  poolInside : ∀ p, (poolRegion (Reduce.reduceBase base)).Contains p → text.Contains p
  poolWords : ∀ i : Fin 17, root.mem.read64 ((poolRegion (Reduce.reduceBase base)).base + BitVec.ofNat 64 (8 * i.val)) =
    BitVec.ofNat 64 Crypto.Ed25519.ScalarReduce.modulusWords[i.val]!
  multiply : MultiplierText (Multiply.mulBase base) root
  multiplyInside : ∀ p,
    Crypto.Ed25519.PointMul.RISCV64.linkedText (Multiply.mulBase base) p ∨
      (Crypto.Ed25519.PointMul.RISCV64.coefficientRegion (Multiply.mulBase base)).Contains p → text.Contains p
  generator : ReadArea scope root (basePointArea base)
  generatorInside : ∀ p, (basePointArea base).Contains p → text.Contains p
  generatorBytes : ∀ i : Fin 128, root.mem.read8 ((basePointArea base).base + BitVec.ofNat 64 i.val) =
    basePointBytes[i.val].toBitVec
  subtract : CallerText Crypto.Ed25519.Sub.RISCV64.instructions ((base + 0x15c0#64)) 200 root
  subtractInside : ∀ p, (Crypto.Ed25519.Sub.RISCV64.Standard.codeRegion ((base + 0x15c0#64))).Contains p → text.Contains p
  subtractSuffix : root.mem.read16 ((base + 0x15c0#64) + 198#64) = 0x0001
  add : CallerText Crypto.Ed25519.PointAdd.RISCV64.instructions (Addition.addBase base) 502 root
  addChild : ∀ op, CallerText (Crypto.Ed25519.PointAdd.RISCV64.childInstructions op)
    (Crypto.Ed25519.PointAdd.RISCV64.childBase (Addition.addBase base) op)
    (Crypto.Ed25519.PointAdd.RISCV64.childRegion (Addition.addBase base) op).bytes root
  coefficient : ReadArea scope root (Crypto.Ed25519.PointAdd.RISCV64.coefficientRegion (Addition.addBase base))
  coefficientBytes : ∀ i : Fin 32, UInt8.ofBitVec (root.mem.read8
    ((Crypto.Ed25519.PointAdd.RISCV64.coefficientRegion (Addition.addBase base)).base + BitVec.ofNat 64 i.val)) =
      Crypto.Ed25519.PointAdd.RISCV64.coefficientBytes[i.val]!
  addInside : ∀ p, (Crypto.Ed25519.PointAdd.RISCV64.instructionRegion (Addition.addBase base)).Contains p ∨
    (∃ op, (Crypto.Ed25519.PointAdd.RISCV64.childRegion (Addition.addBase base) op).Contains p) ∨
    (Crypto.Ed25519.PointAdd.RISCV64.coefficientRegion (Addition.addBase base)).Contains p → text.Contains p
  encode : EncoderText (Encode.encodeBase base) root
  encodeInside : ∀ p,
    ((⟨Encode.encodeBase base, 158⟩ : Region).Contains p ∨
      (Crypto.Ed25519.FePow.RISCV64.entryRegion (Crypto.Ed25519.PointEncode.RISCV64.powerBase (Encode.encodeBase base))).Contains p ∨
      (Crypto.Ed25519.FePow.RISCV64.multiplierRegion (Crypto.Ed25519.PointEncode.RISCV64.powerBase (Encode.encodeBase base))).Contains p ∨
      (Crypto.Ed25519.PointEncode.RISCV64.freezeRegion (Encode.encodeBase base)).Contains p ∨
      (Crypto.Ed25519.PointEncode.RISCV64.exponentRegion (Encode.encodeBase base)).Contains p) → text.Contains p

structure EntryInput (base : Addr) (scope : BorrowScope) (root : CPU) (text : Region) where
  key : KeyInput base scope root text
  linked : Linked base scope root text
  message : ByteList
  extent : Nat
  descriptor : ReadArea scope root (Hash.descriptorArea root extent)
  descriptorAligned : (root.reg 11#5).toNat % 8 = 0
  descriptorLayout : message.WellFormed
  descriptorFit : message.size ≤ extent
  descriptorValue : EncodedByteList root.mem (root.reg 11#5) message
  descriptorFrame : (rootFrame root).Disjoint (Hash.descriptorArea root extent)
  descriptorFlag : (flagArea root).Disjoint (Hash.descriptorArea root extent)
  signature : ReadArea scope root (signatureArea root)
  signatureAligned : (root.reg 12#5).toNat % 8 = 0
  signatureFrame : (rootFrame root).Disjoint (signatureArea root)
  signatureFlag : (flagArea root).Disjoint (signatureArea root)
  flagAligned : (root.reg 13#5).toNat % 8 = 0
  returnEven : (root.reg 1#5).toNat % 2 = 0

theorem EntryInput.countFit {base scope root text} (a : EntryInput base scope root text) :
    64 + a.message.bytes.size < 2^64 := by
  let w := rootFrame root
  let r := Hash.descriptorArea root a.extent
  have wValid : w.base.toNat + 2000 ≤ 2^64 := a.key.caller.frame.noWrap
  have rValid : r.base.toNat + a.extent ≤ 2^64 := a.descriptor.ram.noWrap
  obtain ⟨header, _, offset, payload⟩ := a.descriptorLayout
  have fits := a.descriptorFit
  have apart : w.base.toNat + 2000 ≤ r.base.toNat ∨ r.base.toNat + a.extent ≤ w.base.toNat := by
    by_contra! clash
    let lo := max w.base.toNat r.base.toNat
    have fit : lo < 2^64 := by dsimp [lo]; omega
    apply a.descriptorFrame (BitVec.ofNat 64 lo)
    constructor
    · change w.base.toNat ≤ (BitVec.ofNat 64 lo).toNat ∧ (BitVec.ofNat 64 lo).toNat < w.base.toNat + 2000
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
      dsimp [lo]
      omega
    · change r.base.toNat ≤ (BitVec.ofNat 64 lo).toNat ∧ (BitVec.ofNat 64 lo).toNat < r.base.toNat + a.extent
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
      dsimp [lo]
      omega
  rcases apart with h | h <;> omega

structure SamePublic {base scopeL scopeR s t text}
    (a : EntryInput base scopeL s text) (b : EntryInput base scopeR t text) : Prop where
  decode : KeyPublic s t
  signature : s.reg 12#5 = t.reg 12#5
  scalar : fieldAt s (s.reg 12#5 + 32#64) = fieldAt t (t.reg 12#5 + 32#64)
  message : s.reg 11#5 = t.reg 11#5
  offset : a.message.offset = b.message.offset
  length : a.message.bytes.size = b.message.bytes.size
  flag : s.reg 13#5 = t.reg 13#5
  link : s.reg 1#5 = t.reg 1#5

def specification {base scope root text} (a : EntryInput base scope root text) : Result :=
  reference (fieldAt root (root.reg 10#5)) a.message.bytes (fieldAt root (root.reg 12#5))
    (fieldAt root (root.reg 12#5 + 32#64))

structure Outcome (scope : BorrowScope) (root out : CPU) (spec : Result) : Prop where
  returns : Returned root out spec.status.toBitVec
  flag : out.mem.read64 (root.reg 13#5) = match spec.valid with
    | none => root.mem.read64 (root.reg 13#5)
    | some v => if v then 1#64 else 0#64
  frame : ∀ p, scope.protected p → ¬(rootFrame root).Contains p →
    (spec.valid = none ∨ ¬(flagArea root).Contains p) → out.mem.cells p = root.mem.cells p

end Crypto.Ed25519.Verify.RISCV64
