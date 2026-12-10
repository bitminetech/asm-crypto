import Proofs.BlsG1InSubgroup.RISCVWrapperPreservation
import Proofs.BlsG1InSubgroup.RISCVStack

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot frameSlot_index)
open Crypto.Poly1305.RISCV64 (savedBase savedOffset frameSlotAddress)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_word read64_eq_of_cells)

set_option maxRecDepth 14000
set_option maxHeartbeats 7500000

def savedArea (s : CPU) : Region := ⟨savedBase s,112⟩

theorem saved_slice (s : CPU) : savedArea s = slice (fullStack s) 2384 112 := by
  unfold savedArea savedBase slice fullStack
  congr 1
  bv_omega

theorem saved_valid {s : CPU} (valid : (fullStack s).Valid) : (savedArea s).Valid := by
  rw [saved_slice]
  exact slice_valid _ _ _ valid (by simp [fullStack]) (by decide)

theorem capture_outside {s t : CPU} (capture : CaptureEffect s t)
    (valid : (fullStack s).Valid) (p : Addr) (outside : ¬(savedArea s).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  rw [capture.memory]
  apply writeWords_outside
  have delta := caller_outside_delta (savedArea s) (saved_valid valid) p outside
  change 112 ≤ (p - savedBase s).toNat at delta
  omega

def SavedImage (initial s : CPU) : Prop :=
  ∀ i : Fin 13, s.mem.read64 (savedBase initial + BitVec.ofNat 64 (8 * (i.val : Nat))) =
    initial.reg (frameSlot i.val).register

theorem capture_saved {s t : CPU} (capture : CaptureEffect s t) : SavedImage s t := by
  intro i
  rw [capture.memory]
  exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)

theorem SavedImage.preserved {initial before after : CPU}
    (saved : SavedImage initial before) (valid : (fullStack initial).Valid)
    (frame : ∀ p, (savedArea initial).Contains p → after.mem.cells p = before.mem.cells p) :
    SavedImage initial after := by
  intro i
  rw [read64_eq_of_cells _ (fun j => frame _ (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset (savedArea initial) (saved_valid valid) _ (by
      change 8 * i.val + j.val < 112
      have := i.isLt
      have := j.isLt
      omega)))]
  exact saved i

structure ReturnEffect (initial s out : CPU) : Prop where
  memory : out.mem = s.mem
  stack : out.reg 2#5 = initial.reg 2#5
  pc : out.pc = initial.reg 1#5
  status : out.reg 10#5 = s.reg 10#5
  platform : out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5
  saved : ∀ slot ∈ frameSlots, out.reg slot.register = initial.reg slot.register

theorem release_restores (initial s : CPU)
    (stack : s.reg 2#5 = initial.reg 2#5 - 448#64)
    (link : (initial.reg 1#5).toNat % 2 = 0) (saved : SavedImage initial s) :
    ReturnEffect initial s (runDecoded (wrapperSpan 112 15) s) := by
  obtain ⟨memory,sp,pc,access⟩ := release_effect s
  have regs (r : Reg) (held : r ∈ ([3#5,4#5,10#5] : List Reg)) : (runDecoded (wrapperSpan 112 15) s).reg r = s.reg r :=
    keeps_regs (by decide +kernel) s r held
  have slotAddr (slot : FrameSlot) :
      frameSlotAddress 336 s slot = savedBase initial + BitVec.ofNat 64 (8 * (slot.index : Nat)) := by
    unfold frameSlotAddress savedOffset savedBase
    rw [stack,BitVec.ofNat_add]
    bv_omega
  have returnSlot : s.reg 2#5 + 336#64 = savedBase initial + BitVec.ofNat 64 (8 * (0 : Nat)) := by
    unfold savedBase
    rw [stack]
    bv_omega
  have returned : initial.reg 1#5 &&& ~~~(1#64) = initial.reg 1#5 := Crypto.HMACSHA256.RISCV64.aligned_link _ link
  refine ⟨memory,?_,?_,regs 10#5 (by decide),⟨regs 3#5 (by decide),regs 4#5 (by decide)⟩,?_⟩
  · have sp' : (runDecoded (wrapperSpan 112 15) s).reg 2#5 = s.reg 2#5 + 448#64 := sp
    rw [sp',stack,BitVec.sub_add_cancel]
  · have pc' : (runDecoded (wrapperSpan 112 15) s).pc = s.mem.read64 (s.reg 2#5 + 336#64) &&& ~~~(1#64) := pc
    rw [pc',returnSlot]
    have start := saved ⟨0,by decide⟩
    rw [show s.mem.read64 (savedBase initial + BitVec.ofNat 64 (8 * (0 : Nat))) = initial.reg 1#5 from start]
    exact returned
  · intro slot held
    have slots : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    rw [slots] at held
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp held
    have within := List.mem_range.mp inside
    rw [access _ (slots.symm ▸ List.mem_map.mpr ⟨i,inside,rfl⟩),slotAddr,frameSlot_index ⟨i,within⟩]
    exact saved ⟨i,within⟩

#print axioms capture_outside
#print axioms capture_saved
#print axioms SavedImage.preserved
#print axioms release_restores

end Crypto.BlsG1InSubgroup.RISCV64
