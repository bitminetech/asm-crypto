import Proofs.BlsAggregateKeys.RISCVPublish

namespace Crypto.BlsAggregateKeys.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations execute DataGrants)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index aligned_link)
open Crypto.Poly1305.RISCV64 (frameSlotAddress savedOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Double (pointRegion)

set_option maxRecDepth 19000
set_option maxHeartbeats 2100000

structure Result (s t : CPU) : Prop extends Post s t.mem where
  code : t.reg 10#5 = status (list s)
  stack : t.reg 2#5 = s.reg 2#5
  pc : t.pc = s.reg 1#5
  savedRegs : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

variable {s : Session} {t : Position}

theorem Exit.grants (a : Exit s t) : DataGrants restore (localCPU s t) := by
  apply restore_grants
  intro slot h
  rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  let j : Fin 13 := ⟨i,List.mem_range.mp hi⟩
  change (Access.read (frameSlotAddress 384 (localCPU s t) (frameSlot j.val)) .double).permitted _ = true
  rw [frameSlotAddress,savedOffset,frameSlot_index j]
  have address : (localCPU s t).reg 2#5 + BitVec.ofNat 64 (384 + 8 * j.val) =
      (s.cpu.reg 2#5 - 112#64) + BitVec.ofNat 64 (8 * j.val) := by
    rw [local_reg,a.stack,BitVec.ofNat_add]
    bv_omega
  rw [address]
  exact a.running.read s.saved_valid s.saved_align s.saved_inside (8*j.val) (by simp)
    (by change 8*j.val+8 ≤ 112;omega)

theorem Exit.effects (a : Exit s t) :
    Restored s.cpu (localCPU s t) (execute restore (localCPU s t)) := by
  apply restore_effect s.cpu (localCPU s t) a.stack (aligned_link _ s.res.link)
  intro i
  have word : (saved (localCPU s s.first)).mem.read64 (s.cpu.reg 2#5-112#64+BitVec.ofNat 64 (8 * i.val)) =
      s.cpu.reg (frameSlot i.val).register := by
    rw [(save_effect _).memory]
    exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)
  refine Eq.trans (read64_eq_of_cells _ ?_) word
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have hit := caller_region_contains_offset _ s.saved_valid (8 * i.val+j.val)
    (by change _ < 112;omega)
  exact (local_owned s t _ (s.saved_outside _ hit).1).trans (a.savedEq _ hit)

theorem Exit.finish (a : Exit s t) :
    ∃ u, Route s t (observations restore (localCPU s t)) u ∧ Result s.cpu u.cpu := by
  have r := a.running
  obtain ⟨u,path,v⟩ := r.retire (fragment_replay (fragments s.cpu).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (show (localCPU s t).pc = s.cpu.pc + 208#64 from a.pc) r.loaded r.exec a.grants)
  have h := a.effects
  refine ⟨u,path,⟨?_,?_⟩,(v.reg _).symm.trans (h.status.trans a.value),
    (v.reg _).symm.trans h.stack,v.pc.symm.trans h.returns,fun i => (v.reg _).symm.trans (h.saved i)⟩
  · intro p ok
    have dest : (pointRegion (output s.cpu).base).Valid := s.res.placed.dest
    exact (point_agrees _ _ _ dest (fun x hit => v.cells h.memory x (.inr hit))).trans (a.post.value p ok)
  · intro bad p hit
    exact (v.cells h.memory p (.inr hit)).trans (a.post.failure bad p hit)

end Crypto.BlsAggregateKeys.RISCV64
