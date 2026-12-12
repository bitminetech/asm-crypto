import Proofs.Ed25519Hash.ARM64Opening
import Proofs.HMACSHA256.RegionSlice
import Proofs.Ed25519PublicKey.ARM64AddressGeometry
import Proofs.ARM64.ImportedZeroPad

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (canRead_write64 caller_region_read caller_region_write)
open Crypto.Ed25519.PublicKey.ARM64 (subAligned)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid stackRegion stackRegion_valid)

def openingFrame (s : State) := stackRegion s.sp 1088
def prefixRegion (s : State) (words : Nat) : Region := ⟨s.readReg64 .x0, 8 * words⟩
def countRegion (s : State) : Region := ⟨s.readReg64 .x1, 8⟩

structure OpeningMemory (s : State) (words : Nat) : Prop where
  length : words = 4 ∨ words = 8
  space : 1088 ≤ s.sp.toNat
  aligned : s.sp &&& 15#64 = 0#64
  lengthWord : s.mem.read64 (s.readReg64 .x1) = BitVec.ofNat 64 (8 * words)
  prefixValid : (prefixRegion s words).Valid
  countValid : (countRegion s).Valid
  prefixFrame : (openingFrame s).Disjoint (prefixRegion s words)
  countFrame : (openingFrame s).Disjoint (countRegion s)
  countRead : ∀ p, (countRegion s).Contains p → s.mem.canRead p 1 = true
  prefixRead : ∀ p, (prefixRegion s words).Contains p → s.mem.canRead p 1 = true
  frameWrite : ∀ p, (openingFrame s).Contains p → s.mem.canWrite p 1 = true

private theorem frameWriteAt (s : State) (words : Nat) (m : OpeningMemory s words)
    (off n : Nat) (fit : off + n ≤ 1088) :
    s.mem.canWrite ((openingFrame s).base + BitVec.ofNat 64 off) n = true :=
  caller_region_write _ _ (stackRegion_valid _ _ m.space) m.frameWrite off n fit

private theorem address (s : State) (off : Nat) :
    (openingFrame s).base + BitVec.ofNat 64 off = s.sp - 1088#64 + BitVec.ofNat 64 off := rfl

private theorem enter_grants (s : State) (words : Nat) (m : OpeningMemory s words) : EnterGrants s := by
  refine ⟨beq_iff_eq.mpr m.aligned, subAligned _ 32 (by have := m.space; omega) (by decide) m.aligned,
    ?_, ?_, ?_, ?_⟩
  · exact (show s.mem.canWrite (s.sp - 32#64) 8 = true from
      (show (openingFrame s).base + BitVec.ofNat 64 1056 = s.sp - 32#64 by rw [address]; bv_omega) ▸
      frameWriteAt s words m 1056 8 (by decide))
  · exact (show s.mem.canWrite (s.sp - 32#64 + 8#64) 8 = true from
      (show (openingFrame s).base + BitVec.ofNat 64 1064 = s.sp - 32#64 + 8#64 by rw [address]; bv_omega) ▸
      frameWriteAt s words m 1064 8 (by decide))
  · exact (show s.mem.canWrite (s.sp - 32#64 + 16#64) 8 = true from
      (show (openingFrame s).base + BitVec.ofNat 64 1072 = s.sp - 32#64 + 16#64 by rw [address]; bv_omega) ▸
      frameWriteAt s words m 1072 8 (by decide))
  · exact (show s.mem.canWrite (s.sp - 32#64 + 24#64) 8 = true from
      (show (openingFrame s).base + BitVec.ofNat 64 1080 = s.sp - 32#64 + 24#64 by rw [address]; bv_omega) ▸
      frameWriteAt s words m 1080 8 (by decide))

private theorem saved_outside (s : State) (p : BitVec 64) (valid : (openingFrame s).Valid)
    (away : ¬(openingFrame s).Contains p) : (savedMemory s).cells p = s.mem.cells p := by
  have miss (off : Nat) (fit : off + 8 ≤ 1088) :
      8 ≤ (p - ((openingFrame s).base + BitVec.ofNat 64 off)).toNat := by
    apply Crypto.ARM64.Imported.caller_outside_delta (regionSlice (openingFrame s) off 8)
      (regionSlice_valid _ _ _ valid fit) p
    exact fun hit => away (regionSlice_inside _ _ _ valid fit p hit)
  have away20 : 8 ≤ (p - (s.sp - 32#64 + 24#64)).toNat := by
    rw [← show (openingFrame s).base + BitVec.ofNat 64 1080 = s.sp - 32#64 + 24#64 by rw [address]; bv_omega]
    exact miss 1080 (by decide)
  have away19 : 8 ≤ (p - (s.sp - 32#64 + 16#64)).toNat := by
    rw [← show (openingFrame s).base + BitVec.ofNat 64 1072 = s.sp - 32#64 + 16#64 by rw [address]; bv_omega]
    exact miss 1072 (by decide)
  have away30 : 8 ≤ (p - (s.sp - 32#64 + 8#64)).toNat := by
    rw [← show (openingFrame s).base + BitVec.ofNat 64 1064 = s.sp - 32#64 + 8#64 by rw [address]; bv_omega]
    exact miss 1064 (by decide)
  have away29 : 8 ≤ (p - (s.sp - 32#64)).toNat := by
    rw [← show (openingFrame s).base + BitVec.ofNat 64 1056 = s.sp - 32#64 by rw [address]; bv_omega]
    exact miss 1056 (by decide)
  unfold savedMemory
  dsimp only
  rw [Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ away20,
      Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ away19,
      Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ away30,
      Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ away29]

theorem OpeningMemory.grants (s : State) (words : Nat) (m : OpeningMemory s words) :
    OpeningGrants s words := by
  have enter := enter_grants s words m
  have saved := enter_effect s enter
  have frameValid : (openingFrame s).Valid := stackRegion_valid _ _ m.space
  have header : HeaderGrants (entered s) := by
    constructor
    · apply beq_iff_eq.mpr
      rw [show (entered s).sp = s.sp - 336#64 from saved.2.2.1]
      exact subAligned _ 336 (by have := m.space; omega) (by decide) m.aligned
    · rw [show (entered s).readReg64 .x1 = s.readReg64 .x1 from saved.2.2.2.2.2.1,
          show (entered s).mem = savedMemory s from saved.2.2.2.1]
      unfold savedMemory
      repeat' apply canRead_write64
      exact (by
        have r := caller_region_read _ _ m.countValid m.countRead 0 8 (by change 0 + 8 ≤ 8; decide)
        simpa [countRegion] using r)
    all_goals
      rw [show (entered s).sp = s.sp - 336#64 from saved.2.2.1,
        show (entered s).mem = savedMemory s from saved.2.2.2.1]
      simp only [savedMemory, Crypto.ARM64.Imported.canWrite_write64]
      first
      | exact (show s.mem.canWrite (s.sp - 336#64 + 208#64) 8 = true from
      (show (openingFrame s).base + BitVec.ofNat 64 960 = s.sp - 336#64 + 208#64 by rw [address]; bv_omega) ▸
      frameWriteAt s words m 960 8 (by decide))
      | exact (show s.mem.canWrite (s.sp - 336#64 + 216#64) 8 = true from
      (show (openingFrame s).base + BitVec.ofNat 64 968 = s.sp - 336#64 + 216#64 by rw [address]; bv_omega) ▸
      frameWriteAt s words m 968 8 (by decide))
      | exact (show s.mem.canWrite (s.sp - 336#64 + 224#64) 8 = true from
      (show (openingFrame s).base + BitVec.ofNat 64 976 = s.sp - 336#64 + 224#64 by rw [address]; bv_omega) ▸
      frameWriteAt s words m 976 8 (by decide))
  have h := header_effect (entered s) header
  have source : (described s).readReg64 .x0 = s.readReg64 .x0 :=
    h.2.2.2.1.trans saved.2.2.2.2.1
  have dest : (described s).readReg64 .x11 = (openingFrame s).base + 984#64 := by
    rw [show (described s).readReg64 .x11 = (entered s).sp + 232#64 from h.2.2.2.2.2.1,
      show (entered s).sp = s.sp - 336#64 from saved.2.2.1]
    change s.sp - 336#64 + 232#64 = s.sp - 1088#64 + 984#64
    bv_omega
  have countValue : (entered s).mem.read64 ((entered s).readReg64 .x1) = BitVec.ofNat 64 (8 * words) := by
    rw [show (entered s).readReg64 .x1 = s.readReg64 .x1 from saved.2.2.2.2.2.1,
      show (entered s).mem = savedMemory s from saved.2.2.2.1, ← m.lengthWord]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    apply saved_outside _ _ frameValid
    intro hit
    apply m.countFrame _ ⟨hit, ?_⟩
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ m.countValid i.val i.isLt
  have size : 984 + 8 * words ≤ 1088 := by rcases m.length with rfl | rfl <;> decide
  refine ⟨enter, header, ⟨m.length, h.2.2.2.2.1.trans countValue, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change (prefixRegion (described s) words).Valid
    simpa only [prefixRegion, source] using m.prefixValid
  · change (⟨(described s).readReg64 .x11, 8 * words⟩ : Region).Valid
    rw [dest]
    exact regionSlice_valid _ _ _ frameValid size
  · intro p hit
    apply m.prefixFrame p
    change (⟨(described s).readReg64 .x11, 8 * words⟩ : Region).Contains p ∧
      (prefixRegion (described s) words).Contains p at hit
    refine ⟨regionSlice_inside _ _ _ frameValid size p ?_, ?_⟩
    · rw [dest] at hit
      exact hit.1
    · simpa only [prefixRegion, source] using hit.2
  · intro i fit
    change (described s).mem.canRead ((described s).readReg64 .x0 + BitVec.ofNat 64 (8 * i)) 8 = true
    rw [source, show (described s).mem = _ from h.2.2.2.2.2.2.2.2,
      show (entered s).mem = savedMemory s from saved.2.2.2.1]
    unfold savedMemory
    repeat' apply canRead_write64
    exact caller_region_read _ _ m.prefixValid m.prefixRead _ _ (by change 8 * i + 8 ≤ 8 * words; omega)
  · intro i fit
    change (described s).mem.canWrite ((described s).readReg64 .x11 + BitVec.ofNat 64 (8 * i)) 8 = true
    rw [dest, show (described s).mem = _ from h.2.2.2.2.2.2.2.2,
      show (entered s).mem = savedMemory s from saved.2.2.2.1]
    simp only [savedMemory, Crypto.ARM64.Imported.canWrite_write64, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frameWriteAt s words m (984 + 8 * i) 8 (by omega)

end Crypto.Ed25519.Hash.ARM64
