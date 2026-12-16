import Proofs.BlsG2MulNegX.RISCVCapture

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 460000
namespace Crypto.BlsG2MulNegX.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double.RISCV64 (read_slice write_slice)
open Crypto.Baseline (Region)
variable {base : Addr} {c : Invocation base} {s t : CPU}

theorem frame_eq (s : CPU) : frame s = slice (stackRegion s) 3312 112 := by
  unfold frame slice stackRegion
  congr 1
  bv_omega

theorem frame_valid (c : Invocation base) : (frame c.cpu).Valid := by
  rw [frame_eq]
  exact slice_valid (stackRegion c.cpu) _ _ (c.destValid .stack) (by change 3312+112 ≤ 3424;decide) (by decide)

theorem frame_inside (c : Invocation base) (p : Addr) (hit : (frame c.cpu).Contains p) :
    (stackRegion c.cpu).Contains p := by
  rw [frame_eq] at hit
  exact slice_inside (stackRegion c.cpu) _ _ (c.destValid .stack) (by change 3312+112 ≤ 3424;decide) (by decide) p hit

attribute [local irreducible] writeWords
def Saved (entry s : CPU) := ∀ p, (frame entry).Contains p → s.mem.cells p = (spill entry).cells p

theorem spill_outside {entry : CPU} (valid : (frame entry).Valid) (p : Addr)
    (away : ¬(frame entry).Contains p) : (spill entry).cells p = entry.mem.cells p := by
  have tail := slice_valid _ 16 88 valid (by change 16+88 ≤ 112;decide) (by decide)
  have far : ¬(slice (frame entry) 16 88).Contains p :=
    fun h => away (slice_inside _ _ _ valid (by change 16+88 ≤ 112;decide) (by decide) p h)
  unfold spill
  have awayTail : 8*11 ≤ (p-((frame entry).base+16#64)).toNat := caller_outside_delta _ tail _ far
  rw [writeWords_outside _ _ _ 11 p awayTail]
  exact writeWords_outside _ _ _ _ _ (Nat.le_trans (by decide : 8*1 ≤ 112)
    (caller_outside_delta _ valid p away))

theorem Saved.word {entry : CPU} (h : Saved entry s) (valid : (frame entry).Valid)
    (i : Fin 13) (used : i.val ≠ 1) :
    s.mem.read64 ((frame entry).base + BitVec.ofNat 64 (8 * i.val)) = entry.reg (frameSlot i.val).register := by
  have eq : s.mem.read64 ((frame entry).base + BitVec.ofNat 64 (8 * i.val)) =
      (spill entry).read64 ((frame entry).base + BitVec.ofNat 64 (8 * i.val)) := by
    refine read64_eq_of_cells _ ?_
    intro j
    apply h
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by change 8 * i.val+j.val < 112;omega)
  rw [eq]
  unfold spill
  by_cases zero : i.val = 0
  · rw [zero]
    let head := writeWords entry.mem (frame entry).base (fun _ => entry.reg 1) 1
    refine Eq.trans (b := head.read64 ((frame entry).base+BitVec.ofNat 64 (8*0))) ?_
      (writeWords_word _ _ (fun _ => entry.reg 1) 1 0 (by decide) (by decide))
    refine read64_eq_of_cells _ ?_
    intro j
    have tail := slice_valid _ 16 88 valid (by change 16+88 ≤ 112;decide) (by decide)
    refine writeWords_outside _ _ _ _ _ ?_
    refine caller_outside_delta _ tail _ ?_
    intro hit
    apply slices_disjoint _ 0 8 16 88 valid (by decide) (by change 16+88 ≤ 112;decide) (by decide) (by decide) _
    exact ⟨caller_region_contains_offset _ (slice_valid _ 0 8 valid (by change 0+8 ≤ 112;decide) (by decide)) j.val j.isLt,hit⟩
  · have k : i.val = i.val-2+2 := by omega
    have place : (frame entry).base + BitVec.ofNat 64 (8 * i.val) =
        (frame entry).base + 16#64 + BitVec.ofNat 64 (8 * (i.val-2)) := by
      rw [BitVec.add_assoc,show 16#64 = BitVec.ofNat 64 16 from rfl,← BitVec.ofNat_add,
          show 16+8 * (i.val-2) = 8 * i.val by omega]
    rw [place,writeWords_word _ _ _ 11 (i.val-2) (by omega) (by decide),← k]

#print axioms Saved.word
end Crypto.BlsG2MulNegX.RISCV64
