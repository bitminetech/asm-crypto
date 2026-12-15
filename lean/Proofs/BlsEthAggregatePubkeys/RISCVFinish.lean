import Proofs.BlsEthAggregatePubkeys.RISCVCompression

namespace Crypto.BlsEthAggregatePubkeys.RISCV64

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

open Crypto.BlsFpFromBytes64.RISCV64 (double_read_window)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells)
open Crypto.ARM64.Imported (canRead_cells_eq)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

structure Post (s : CPU) (m : Arm64.Memory) : Prop where
  value : ∀ bytes, reference (list s) = .ok bytes → (readLimbs m (output s).base).bytes = bytes
  failure : status (list s) ≠ 0#64 → ∀ p, (output s).Contains p → m.cells p = s.mem.cells p

structure Exit (s : Session) (t : Position) : Prop where
  running : Live s t
  pc : t.cpu.pc = s.cpu.pc + 48#64
  stack : t.cpu.reg 2#5 = (layoutAt s.cpu).low
  value : t.cpu.reg 10#5 = status (list s.cpu)
  savedEq : Saved s t
  post : Post s.cpu t.cpu.mem

structure Result (s t : CPU) : Prop extends Post s t.mem where
  code : t.reg 10#5 = status (list s)
  stack : t.reg 2#5 = s.reg 2#5
  pc : t.pc = s.reg 1#5
  savedRegs : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

variable {s : Session} {t : Position}


theorem Selected.reject (h : Selected s t) (bad : status (list s.cpu) ≠ 0#64) : Exit s t := by
  refine ⟨h.active.live,by rw [h.pc,destination,if_neg bad],h.stack,h.code,h.saved,?_,fun _ => h.unchanged⟩
  intro bytes ok
  exact False.elim (bad (by rw [status,ok];rfl))

theorem Compressed.success (h : Compressed s t) (live : Live s t) :
    ∃ u, Route s t (observations success (localCPU s t)) u ∧ Exit s u := by
  obtain ⟨u,run,v⟩ := live.retire (fragment_replay (fragments s.cpu).2.2.2.2.2.1
    (show (localCPU s t).pc = s.cpu.pc + 46#64 from h.pc) live.loaded live.exec
    (success_events _).1)
  obtain ⟨val,mem,sp,pc⟩ := success_effect (localCPU s t)
  refine ⟨u,run,live.next run,by rw [← v.pc,pc,local_pc,h.pc,BitVec.add_assoc];rfl,
    (v.reg _).symm.trans (sp.trans h.stack),(v.reg _).symm.trans (val.trans h.ok.symm),
    v.saved mem h.saved,?_,fun bad => False.elim (bad h.ok)⟩
  intro bytes ok
  exact (congrArg (fun w : BlsFpNeg.Words => w.bytes)
    (words_of_same_cells _ s.res.out.extent (by change 48 ≤ 48;decide)
      (fun p hit => v.cells mem p (.inr hit)))).trans (h.value bytes ok)

theorem Exit.read (a : Exit s t) (p : Addr) (hit : (slots s.cpu).Contains p) :
    (localCPU s t).mem.canRead p 1 = true := by
  obtain ⟨x,_,k⟩ := s.enter
  have own := s.saved_inside p hit
  rw [canRead_cells_eq (localCPU s t).mem x.cpu.mem p 1 (by
    intro i hi
    have eq := (local_owned s t p (.inl own)).trans ((a.savedEq p hit).trans (k.saved p hit).symm)
    simpa [show i = 0 by omega] using eq)]
  exact (k.active.grants p (.inr (.inl own))).2 (s.res.readStack p own)

theorem Exit.grants (a : Exit s t) : DataGrants restore (localCPU s t) := by
  apply restore_grants
  intro slot h
  rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  let j : Fin 13 := ⟨i,List.mem_range.mp hi⟩
  change (Access.read (frameSlotAddress 144 (localCPU s t) (frameSlot j.val)) .double).permitted _ = true
  rw [frameSlotAddress,savedOffset,frameSlot_index j]
  have address : (localCPU s t).reg 2#5 + BitVec.ofNat 64 (144 + 8 * j.val) =
      (s.cpu.reg 2#5 - 112#64) + BitVec.ofNat 64 (8 * j.val) := by
    rw [local_reg,a.stack,BitVec.ofNat_add]
    change s.cpu.reg 2#5 - 256#64 + (144#64 + BitVec.ofNat 64 (8*j.val)) = _
    bv_omega
  rw [address]
  exact double_read_window s.saved_valid s.saved_align a.read (8*j.val) (by simp)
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
  exact (local_owned s t _ (.inl (s.saved_inside _ hit))).trans (a.savedEq _ hit)

theorem Exit.finish (a : Exit s t) :
    ∃ u, Route s t (observations restore (localCPU s t)) u ∧ Result s.cpu u.cpu := by
  have r := a.running
  obtain ⟨u,path,v⟩ := r.retire (fragment_replay (fragments s.cpu).2.2.2.2.2.2
    (show (localCPU s t).pc = s.cpu.pc + 48#64 from a.pc) r.loaded r.exec a.grants)
  have h := a.effects
  refine ⟨u,path,⟨?_,?_⟩,(v.reg _).symm.trans (h.status.trans a.value),
    (v.reg _).symm.trans h.stack,v.pc.symm.trans h.returns,fun i => (v.reg _).symm.trans (h.saved i)⟩
  · intro bytes ok
    exact (congrArg (fun w : BlsFpNeg.Words => w.bytes)
      (words_of_same_cells _ s.res.out.extent (by change 48 ≤ 48;decide)
        (fun p hit => v.cells h.memory p (.inr hit)))).trans (a.post.value bytes ok)
  · intro bad p hit
    exact (v.cells h.memory p (.inr hit)).trans (a.post.failure bad p hit)

end Crypto.BlsEthAggregatePubkeys.RISCV64
