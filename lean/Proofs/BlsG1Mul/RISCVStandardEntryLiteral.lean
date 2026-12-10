import Proofs.BlsG1Mul.RISCVStandardEntrySelection

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.P256.PointLoad.ARM64 (Readable)
open Crypto.BlsFp12Conjugate (slice_inside)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def entryLiteral (s : CPU) : Region :=
  ⟨s.pc + BitVec.ofInt 64 Crypto.BlsG1MulProfileImage.riscvInfinityDelta, 144⟩

structure EntryLiteral (s : CPU) : Prop where
  readable : Readable s.mem (entryLiteral s)
  aligned : (entryLiteral s).base.toNat % 8 = 0
  apart : (entryStack s).Disjoint (entryLiteral s)
  loaded : InfinityModelLoaded s.mem (entryLiteral s).base

theorem captured_literal (s : CPU) {events}
    (path : Replay (imagesAt s) s events (captured s))
    (stack : (captured s).reg 2#5 = s.reg 2#5 - 544#64)
    (literal : (captured s).reg 21#5 = (entryLiteral s).base)
    (memory : (captured s).mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (s.reg 2#5-112#64)
      (fun i => s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i).register) 13)
    (valid : (entryStack s).Valid) (res : EntryLiteral s) :
    LiteralResources (captured s) := by
  have reg : literalRegion (captured s) = entryLiteral s := by
    unfold literalRegion entryLiteral
    rw [literal]
    rfl
  have coreInside (p) (hit : (activeStack (captured s)).Contains p) : (entryStack s).Contains p := by
    rw [core_slice s (captured s) stack] at hit
    exact slice_inside _ _ _ valid (by change _ ≤ 2048; decide) (by decide) p hit
  have savedInside (p) (hit : (savedArea s).Contains p) : (entryStack s).Contains p := by
    rw [saved_slice] at hit
    exact slice_inside _ _ _ valid (by change _ ≤ 2048; decide) (by decide) p hit
  have savedAway : (savedArea s).Disjoint (entryLiteral s) := by
    intro p both
    exact res.apart p ⟨savedInside p both.1, both.2⟩
  have preserve (p) (outside : ¬(savedArea s).Contains p) :
      (captured s).mem.cells p = s.mem.cells p :=
    capture_outside s (saved_valid s valid) memory p outside
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reg]; exact readable_preserved s s (captured s) _ path res.readable
  · rw [literal]; exact res.aligned
  · rw [reg]; intro p both; exact res.apart p ⟨coreInside p both.1, both.2⟩
  · rw [literal]
    intro i
    rw [← res.loaded i]
    apply Crypto.ARM64.Imported.read8_of_cell
    apply preserve
    intro hit
    apply savedAway _ ⟨hit, ?_⟩
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ res.readable.valid _ i.isLt

#print axioms captured_literal
end Crypto.BlsG1Mul.Standard.RISCV64
