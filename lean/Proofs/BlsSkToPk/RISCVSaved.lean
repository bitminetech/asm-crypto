import Proofs.BlsSkToPk.RISCVSchedule

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (view restricted_scope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
variable {base : Addr} {s t u : CPU}

open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index aligned_link)
open Crypto.Poly1305.RISCV64 (frameSlotAddress savedOffset)
open Crypto.ARM64.Imported (caller_region_read canRead_cells_eq)
open Crypto.X25519.Invert.RISCV64 (execute DataGrants)

def Saved (s t : CPU) := ∀ p, (layoutAt s).savedArea.Contains p →
    t.mem.cells p = (launched s).mem.cells p

theorem Resources.savedInside (r : Resources s) :
    ∀ p, (layoutAt s).savedArea.Contains p → (layoutAt s).area.Contains p :=
  r.good.inside 2368 112 (by change _ ≤ 2480; decide)

theorem load_slots (r : Resources s) (same : Saved s t)
    (sp : t.reg 2#5 = (layoutAt s).low) :
    DataGrants restore t ∧ Restored s t (execute restore t) := by
  let area := (layoutAt s).savedArea
  have valid : area.Valid := r.good.extent 2368 112 (by change _ ≤ 2480; decide)
  have baseEq : area.base = s.reg 2#5 - 112#64 := by
    dsimp only [area]
    rw [r.good.saved_eq]
    rfl
  have fits : ∀ i : Fin 13, 8 * i.val + 8 ≤ area.bytes := by
    intro i; change 8 * i.val+8 ≤ 112; omega
  have readable (p) (hit : area.Contains p) : t.mem.canRead p 1 = true := by
    rw [canRead_cells_eq t.mem (launched s).mem p 1 (by
      intro j hj
      simpa [show j = 0 by omega] using same p hit)]
    exact keep_read (launch_path s r.start.parser.code r.start.rights r.start.save)
      p (r.start.stackRead p (r.savedInside _ hit))
  constructor
  · apply restore_grants
    intro slot h
    rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel] at h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    let j : Fin 13 := ⟨i,List.mem_range.mp hi⟩
    change (Access.read (frameSlotAddress 320 t (frameSlot j.val)) .double).permitted t.mem = true
    rw [frameSlotAddress,savedOffset,frameSlot_index j]
    have address : t.reg 2#5 + BitVec.ofNat 64 (320 + 8 * j.val) =
        (s.reg 2#5 - 112#64) + BitVec.ofNat 64 (8 * j.val) := by
      rw [sp, BitVec.ofNat_add]
      change s.reg 2#5 - 432#64 + (320#64 + BitVec.ofNat 64 (8 * j.val)) = _
      bv_omega
    rw [address]
    have hr := caller_region_read t.mem area valid readable (8*j.val) 8 (fits j)
    rw [baseEq] at hr
    have align := (Bool.and_eq_true_iff.mp (r.start.save j)).1
    exact Bool.and_eq_true_iff.mpr ⟨align,hr⟩
  · apply restore_effect s t sp (aligned_link _ r.linkAligned)
    intro i
    have word : (launched s).mem.read64 (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i.val)) =
        s.reg (frameSlot i.val).register := by
      rw [launched,(launch_effect s.pc s rfl).memory,(save_effect s).memory]
      exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)
    refine Eq.trans (read64_eq_of_cells _ ?_) word
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,← baseEq]
    exact same _ (caller_region_contains_offset area valid _ (by have := fits i;omega))

end Crypto.BlsSkToPk.RISCV64
