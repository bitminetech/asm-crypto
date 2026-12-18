import Proofs.BlsMiller.X86Tables
import Proofs.BlsMillerAdd.Constant
import Proofs.BlsFp6Mul.X86Context

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1450000
namespace Crypto.BlsMiller.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Add.X86_64 (CanRead CanWrite linkRegion)

variable [FeatureProfile]

def extent {k : Bool} (s : Cpu) (i : Image k) : Region :=
  ⟨i.addr s,byteLength (i.bytes s)⟩

def scopeAt (k : Bool) (s : Cpu) (l : Layout) (own : Nat) : BorrowScope where
  shared p := (∃ i : Image k, (extent s i).Contains p) ∨
    (∃ op, (arithmeticPool k s op).Contains p) ∨ (negPool k s).Contains p ∨
    (k = true ∧ (oneRegion s).Contains p) ∨ (linkRegion s).Contains p ∨ externalInput l p
  exclusive := owned l own

structure Bounds (k : Bool) (s : Cpu) (l : Layout) (own : Nat) : Prop where
  space : Space l own
  aligned : Aligned l
  kind : l.addition = k
  room : 320 ≤ l.spill.bytes
  codeValid : ∀ i : Image k, (extent s i).Valid
  codeFixed : ∀ i : Image k, Fixed l own (extent s i)
  arithmeticValid : ∀ op, (arithmeticPool k s op).Valid
  arithmeticFixed : ∀ op, Fixed l own (arithmeticPool k s op)
  negValid : (negPool k s).Valid
  negFixed : Fixed l own (negPool k s)
  linkValid : (linkRegion s).Valid
  linkFixed : Fixed l own (linkRegion s)

abbrev ByteGrants (l : Layout) (own : Nat) (a : Authority) :=
  Grants l own (fun p => X86.canonical p = true ∧ a.readable p)
    (fun p => X86.canonical p = true ∧ a.writable p)

structure Context (k : Bool) (s : Cpu) (a : Authority) (l : Layout) (own : Nat) (curr : Cpu) : Prop where
  bounds : Bounds k s l own
  code : ∀ i : Image k, loaded (i.bytes s) (i.addr s) curr
  codeRights : ∀ i : Image k, CodeAuthority (i.bytes s) (i.addr s) a
  memory : ByteGrants l own a
  readArithmetic : ∀ op, CanRead (arithmeticPool k s op) a
  arithmetic : ∀ op, readWords (byteView curr.mem) (arithmeticPool k s op).base = modulusWords
  inverse : curr.mem.readSize .q ((arithmeticPool k s .multiply).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse
  readNeg : CanRead (negPool k s) a
  neg : readWords (byteView curr.mem) (negPool k s).base = modulusWords
  one : k = true → BlsMillerAdd.Constant l own (byteView curr.mem) (oneRegion s).base
  readOne : k = true → CanRead (oneRegion s) a

variable {k : Bool} {s curr out : Cpu} {l : Layout} {own : Nat} {a : Authority}

theorem Bounds.holds (b : Bounds k s l own) : ImageBorrow k s (scopeAt k s l own) :=
  ⟨fun i n h => .inl (.inl ⟨i, caller_region_contains_offset _ (b.codeValid i) n h⟩)⟩

theorem pool_width (s : Cpu) (k : Bool) : (arithmeticPool k s .multiply).bytes = 56 := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> rfl

theorem Context.advance (c : Context k s a l own curr)
    (same : ∀ p, ¬owned l own p → (byteView out.mem).cells p = (byteView curr.mem).cells p) :
    Context k s a l own out := by
  have first (r : Region) (v : r.Valid) (w : 48 ≤ r.bytes) (f : Fixed l own r) :
      readWords (byteView out.mem) r.base = readWords (byteView curr.mem) r.base := by
    have valid : (BlsFp2Mul.fieldRegion r.base).Valid := by
      change r.base.toNat + r.bytes ≤ 2^64 at v
      change r.base.toNat + 48 ≤ 2^64
      omega
    apply BlsFp2Mul.read_field_agree _ valid
    intro p h
    change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + 48 at h
    exact same p (fun hit => f p hit ⟨h.1,by omega⟩)
  refine ⟨c.bounds,?_,c.codeRights,c.memory,c.readArithmetic,?_,?_,c.readNeg,?_,
    fun e => (c.one e).preserve same,c.readOne⟩
  · intro image i inside
    have held := caller_region_contains_offset _ (c.bounds.codeValid image) i inside
    have fixed := same _ (fun hit => c.bounds.codeFixed image _ hit held)
    exact (congrArg UInt8.ofBitVec (byte_from_cells fixed)).trans (c.code image i inside)
  · intro op
    apply Eq.trans _ (c.arithmetic op)
    apply first _ (c.bounds.arithmeticValid op) _ (c.bounds.arithmeticFixed op)
    cases op with
    | add | subtract => exact Nat.le_refl 48
    | multiply => rw [pool_width]; decide
  · rw [← c.inverse,byteView_read64,byteView_read64]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    apply same
    intro hit
    apply c.bounds.arithmeticFixed .multiply _ hit
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.bounds.arithmeticValid .multiply) _
      (by rw [pool_width]; have := j.isLt; omega)
  · exact (first _ c.bounds.negValid (Nat.le_refl 48) c.bounds.negFixed).trans c.neg

#print axioms Bounds.holds
#print axioms pool_width
#print axioms Context.advance

end Crypto.BlsMiller.X86_64
