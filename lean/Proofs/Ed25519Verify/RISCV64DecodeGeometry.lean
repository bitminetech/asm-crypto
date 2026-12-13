import Proofs.Ed25519Verify.RISCV64Cursor

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PointDecode.RISCV64
  (LinkedFields linkedAreas SourceSlot literalArea literalValue fieldOperations
    storageArea callOutput inputArea CallerGeometry)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea fieldAt)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)

structure ReadArea (scope : BorrowScope) (s : CPU) (r : Region) : Prop where
  ram : RAMWindow r.base r.bytes
  holds : ∀ p, r.Contains p → scope.protected p
  read : ∀ p, r.Contains p → s.mem.canRead p 1 = true

structure DecoderImages (base : Addr) (scope : BorrowScope) (s : CPU) (text : Region) : Prop where
  linked : LinkedFields base s
  codeInside : ∀ r ∈ linkedAreas base, ∀ p, r.Contains p → text.Contains p
  codeRAM : ∀ r ∈ linkedAreas base, RAMWindow r.base r.bytes
  codeHeld : ∀ p, text.Contains p → scope.protected p
  literals : ∀ off, SourceSlot (.literal off) → ReadArea scope s (literalArea base off)
  literalInside : ∀ off, SourceSlot (.literal off) → ∀ p, (literalArea base off).Contains p → text.Contains p
  exactLiterals : ∀ off, SourceSlot (.literal off) →
    fieldAt s (literalArea base off).base = literalValue fieldOperations off

inductive DecoderRead (base : Addr) (s : CPU) (p : Addr) : Prop
  | input : (inputArea s).Contains p → DecoderRead base s p
  | literal : ∀ off, SourceSlot (.literal off) → (literalArea base off).Contains p → DecoderRead base s p
  | code : ∀ r ∈ linkedAreas base, r.Contains p → DecoderRead base s p

def decoderScope (base : Addr) (s : CPU) : BorrowScope :=
  ⟨DecoderRead base s, fun p => (storageArea s).Contains p ∨ (callOutput s).Contains p⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem decoder_geometry {root s : CPU} {base scope text}
    (frame : RAMWindow (rootFrame root).base 2000)
    (read : ∀ p, (rootFrame root).Contains p → s.mem.canRead p 1 = true)
    (write : ∀ p, (rootFrame root).Contains p → s.mem.canWrite p 1 = true)
    (owns : ∀ p, (rootFrame root).Contains p → scope.exclusive p)
    (space : 2000 ≤ (root.reg 2#5).toNat)
    (spAlign : (root.reg 2#5).toNat % 16 = 0)
    (depth : s.reg 2#5 = root.reg 2#5 - 720#64)
    (out : s.reg 11#5 = s.reg 2#5)
    (align : base.toNat % 8 = 0)
    (input : ReadArea scope s (inputArea s))
    (inputAlign : (inputArea s).base.toNat % 8 = 0)
    (inputDisjoint : (rootFrame root).Disjoint (inputArea s))
    (textDisjoint : (rootFrame root).Disjoint text)
    (images : DecoderImages base scope s text) :
    CallerGeometry base (decoderScope base s) s ∧
      Crypto.Ed25519.PublicKey.RISCV64.Qualified.Contained (decoderScope base s) scope := by
  have store : regionSlice (rootFrame root) 544 736 = storageArea s := by
    unfold regionSlice rootFrame Crypto.HMACSHA256.stackRegion storageArea
    congr 1
    rw [depth]
    bv_omega
  have output : regionSlice (rootFrame root) 1280 128 = callOutput s := by
    unfold regionSlice rootFrame Crypto.HMACSHA256.stackRegion callOutput
    congr 1
    rw [out, depth]
    bv_omega
  have stackRAM : RAMWindow (storageArea s).base 736 := by
    rw [← store]
    exact frame.offset (by decide) (by decide)
  have outRAM : RAMWindow (callOutput s).base 128 := by
    rw [← output]
    exact frame.offset (by decide) (by decide)
  have storageInside : ∀ p, (storageArea s).Contains p → (rootFrame root).Contains p := by
    rw [← store]
    exact regionSlice_inside _ _ _ frame.noWrap (by change _ ≤ 2000; decide)
  have outputInside : ∀ p, (callOutput s).Contains p → (rootFrame root).Contains p := by
    rw [← output]
    exact regionSlice_inside _ _ _ frame.noWrap (by change _ ≤ 2000; decide)
  have sp : (s.reg 2#5).toNat % 16 = 0 := by rw [depth]; bv_omega
  have exceeds : 736 ≤ (s.reg 2#5).toNat := by
    rw [depth, BitVec.toNat_sub_of_le (by change 720 ≤ (root.reg 2#5).toNat; omega)]
    change 736 ≤ (root.reg 2#5).toNat - 720
    omega
  have insideRAM {r : Region} (valid : RAMWindow r.base r.bytes) {p : Addr} (point : r.Contains p) :
      RAMWindow p 1 := by
    rcases point with ⟨lo, hi⟩
    let i := p.toNat - r.base.toNat
    have eq : r.base + BitVec.ofNat 64 i = p := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have v : r.base.toNat + i = p.toNat := by dsimp [i]; omega
      rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 from (Nat.le_of_lt_succ (Nat.lt_succ_of_le (Nat.sub_le _ _))).trans_lt p.isLt),
        v, Nat.mod_eq_of_lt p.isLt]
    rw [← eq]
    exact valid.offset (by dsimp [i]; omega) (by decide)
  have exclusive {p : Addr} (h : (decoderScope base s).exclusive p) : scope.exclusive p :=
    h.elim (fun h => owns p (storageInside p h)) (fun h => owns p (outputInside p h))
  have held {p : Addr} (h : (decoderScope base s).shared p) : scope.protected p := by
    cases h with
    | input h => exact input.holds p h
    | code r member h => exact images.codeHeld p (images.codeInside r member p h)
    | literal off member h => exact (images.literals off member).holds p h
  refine ⟨?_, ⟨fun _ h => h.elim held (fun h => .inr (exclusive h)), fun _ h => exclusive h⟩⟩
  refine {
    baseAligned := align, stackAligned := sp, stackFits := exceeds
    stack := ⟨stackRAM, ?_, ?_, ?_⟩
    input := input.ram, inputAligned := inputAlign, inputRead := input.read
    output := outRAM, outputAligned := ?_, outputWrite := fun p h => write p (outputInside p h)
    literals := fun o h => (images.literals o h).ram
    literalRead := fun o h => (images.literals o h).read
    exactLiterals := images.exactLiterals, linked := images.linked
    stackInput := fun p h => inputDisjoint p ⟨storageInside p h.1, h.2⟩
    stackOutput := ?_
    inputOutput := fun p h => inputDisjoint p ⟨outputInside p h.2, h.1⟩
    stackCode := fun r member p h => textDisjoint p ⟨storageInside p h.1, images.codeInside r member p h.2⟩
    outputCode := fun r member p h => textDisjoint p ⟨outputInside p h.1, images.codeInside r member p h.2⟩
    stackLiteral := fun o member p h => textDisjoint p ⟨storageInside p h.1, images.literalInside o member p h.2⟩
    outputLiteral := fun o member p h => textDisjoint p ⟨outputInside p h.1, images.literalInside o member p h.2⟩
    protection := ?_
    stackScope := fun _ => Or.inl, outputScope := fun _ => Or.inr
    inputScope := fun _ => .input, literalScope := fun _ h _ => .literal _ h
    codeScope := fun _ h _ => .code _ h }
  · change (s.reg 2#5 - 736#64).toNat % 8 = 0
    bv_omega
  · intro i fit
    exact read _ (storageInside _ (caller_region_contains_offset _ stackRAM.noWrap i fit))
  · intro i fit
    exact write _ (storageInside _ (caller_region_contains_offset _ stackRAM.noWrap i fit))
  · change (s.reg 11#5).toNat % 8 = 0
    rw [out]
    omega
  · rw [← store, ← output]
    exact regionSlices_disjoint _ _ _ _ _ frame.noWrap (by decide) (by change _ ≤ 2000; decide)
  · intro p h
    change DecoderRead base s p ∨ ((storageArea s).Contains p ∨ (callOutput s).Contains p) at h
    rcases h with src | writes
    · cases src with
      | input h => exact insideRAM input.ram h
      | literal o m h => exact insideRAM (images.literals o m).ram h
      | code r m h => exact insideRAM (images.codeRAM r m) h
    · exact writes.elim (insideRAM stackRAM) (insideRAM outRAM)

end Crypto.Ed25519.Verify.RISCV64
