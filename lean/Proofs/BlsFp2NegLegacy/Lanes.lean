import Proofs.BlsFp2NegLegacy.Memory
import Proofs.BlsFp12Conjugate.RegionSlice

set_option autoImplicit false
namespace Crypto.BlsFp2NegLegacy
open Crypto.X25519.Add (Word)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Add.ARM64 (fieldRegion readCoefficients high_outside)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (modulusWords modulus)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

def lane (base : Word) (high : Bool) := if high then base + 48#64 else base
def block (p : Word) := Region.mk p 48

theorem lane_valid {p : Word} (h : (fieldRegion p).Valid) (high : Bool) :
    (block (lane p high)).Valid := by
  cases high
  · simpa [slice, fieldRegion, block, lane] using
      slice_valid _ 0 48 h (by change 0 + 48 ≤ 96; decide) (by decide)
  · exact slice_valid _ 48 48 h (by change 48 + 48 ≤ 96; decide) (by decide)

theorem lane_apart {p : Word} {r : Region} (h : (fieldRegion p).Valid)
    (apart : r.Disjoint (fieldRegion p)) (high : Bool) :
    r.Disjoint (block (lane p high)) := by
  intro addr both
  apply apart addr
  refine ⟨both.1, ?_⟩
  have held := both.2
  cases high
  · apply slice_inside _ 0 48 h (by change 0 + 48 ≤ 96; decide) (by decide) addr
    simpa [slice, fieldRegion, block, lane] using held
  · exact slice_inside _ 48 48 h (by change 48 + 48 ≤ 96; decide) (by decide) addr held

structure Layout (m : Arm64.Memory) (tmp src dst table : Word) : Prop where
  input : (fieldRegion src).Valid
  output : (fieldRegion dst).Valid
  scratch : (block tmp).Valid
  constants : (block table).Valid
  scratchInput : (block tmp).Disjoint (fieldRegion src)
  scratchOutput : (block tmp).Disjoint (fieldRegion dst)
  scratchTable : (block tmp).Disjoint (block table)
  tableOutput : (block table).Disjoint (fieldRegion dst)
  overlap : dst = src ∨ (fieldRegion dst).Disjoint (fieldRegion src)
  bound : (readCoefficients m src).canonical
  pool : readWords m table = modulusWords

variable {m a b : Arm64.Memory} {tmp src dst table : Word}

theorem Layout.upper (h : Layout m tmp src dst table)
    (low : Phase m a b tmp src dst (src + 48#64)) :
    (readWords b (src + 48#64)).value < modulus := by
  rw [low.keeps (high_outside dst src h.output h.input h.overlap)]
  exact h.bound.2

theorem Layout.constant (h : Layout m tmp src dst table)
    (low : Phase m a b tmp src dst table) : readWords b table = modulusWords := by
  have apart := lane_apart h.output h.tableOutput false
  apply Eq.trans _ h.pool
  apply low.keeps
  intro j
  exact caller_outside_delta _ (lane_valid h.output false) _ (fun hit =>
    apart _ ⟨caller_region_contains_offset _ h.constants _ j.isLt, hit⟩)

end Crypto.BlsFp2NegLegacy
