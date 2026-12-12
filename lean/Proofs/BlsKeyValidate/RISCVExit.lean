import Proofs.BlsKeyValidate.RISCVPublish
import Proofs.BlsKeyValidate.RISCVAdmission

set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace Crypto.BlsKeyValidate.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees)
open Crypto.BlsKeyValidatePoint.RISCV64 (Path native_agree_reg slot_index_bound)
open Crypto.AES128CTR.RISCV64 (DataGrants observations runDecoded)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes read_region write_region)
open Crypto.BlsG1InSubgroup.RISCV64 (RegionCells)
open Crypto.Poly1305.RISCV64 (frameSlotAddress savedBase savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot FrameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct canRead_write64 write64_cells_outside)
open Crypto.BlsFp12Conjugate (slices_disjoint)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_register restricted_write)

def savedImage (s : CPU) : CPU :=
  s.write (writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13)

def Saved (s t : CPU) : Prop := RegionCells (saved s) (savedImage s) t

theorem saved_launch {base : Addr} {s t : CPU} (r : Resources base s) (pc : s.pc = base)
    (agree : BorrowAgreement (scopeAt base s).protected (runDecoded launch s) t) : Saved s t := by
  intro p hit
  exact (agree.memory p (.inr (.inl (saved_inside r hit)))).symm.trans
    (congrArg (·.cells p) (launch_effect pc).memory)

theorem saved_disjoint {base : Addr} {s t : CPU} (r : Resources base s) (entry : Arrival base s t) (p : Addr)
    (hit : (saved s).Contains p) (write : (BlsKeyValidatePoint.RISCV64.scopeAt (pointBase base) t).exclusive p) : False := by
  obtain ⟨stack, _, output⟩ := child_regions entry
  have valid := stack_valid r
  rcases write with stk | dst
  · exact slices_disjoint (fullStack s) 0 2768 2912 104 valid (by decide) (by decide : 2912 + 104 ≤ 3024)
      (by decide) (by decide) p ⟨stack ▸ stk, hit⟩
  · exact slices_disjoint (fullStack s) 2768 144 2912 104 valid (by decide) (by decide : 2912 + 104 ≤ 3024)
      (by decide) (by decide) p ⟨(show (stage s).Contains p from output ▸ dst), hit⟩

theorem saved_slot_address {s t : CPU} (sp : t.reg 2#5 = s.reg 2#5 - 256#64) (slot : FrameSlot) :
    frameSlotAddress 144 t slot = (saved s).base + BitVec.ofNat 64 (8 * slot.index) := by
  rw [frameSlotAddress, sp, saved_base]
  simp only [savedOffset, savedBase, BitVec.ofNat_add]
  bv_omega

theorem frame_word {base : Addr} {s t u : CPU} (r : Resources base s) (savedCells : Saved s u)
    (sp : t.reg 2#5 = s.reg 2#5 - 256#64) (slot : FrameSlot) (member : slot ∈ frameSlots) :
    u.mem.read64 (frameSlotAddress 144 t slot) = s.reg slot.register := by
  have index := slot_index_bound slot member
  have fixed : slot = frameSlot slot.index := by
    have all : ∀ a ∈ frameSlots, a = frameSlot a.index := by decide +kernel
    exact all slot member
  have same := savedCells.word (saved_valid r) (8 * slot.index) (by change 8 * slot.index + 8 ≤ 104; omega)
  rw [saved_slot_address sp, same, saved_base]
  exact (writeWords_word s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13
    slot.index index (by decide)).trans (congrArg (fun f : FrameSlot => s.reg f.register) fixed.symm)

theorem preserved_slots {base : Addr} {s t : CPU} (r : Resources base s)
    (dst : t.reg 18#5 = s.reg 11#5) (before : Saved s t) : Saved s (published t) := by
  intro p hit
  have apart : ¬(output s).Contains p := fun h => r.stackOutput p ⟨saved_inside r hit, h⟩
  have distance : 8 ≤ (p - (output s).base).toNat := by
    by_contra! near
    have inRange := caller_region_contains_offset (output s) r.outputValid _ near
    rw [address_reconstruct] at inRange
    exact apart inRange
  have pub := publish_effect t
  rw [pub.memory, dst]
  exact (write64_cells_outside t.mem (output s).base p (flagWord t) distance).trans (before p hit)

theorem finish_permissions {base : Addr} {s t : CPU} (r : Resources base s)
    (sp : t.reg 2#5 = s.reg 2#5 - 256#64) (dst : t.reg 18#5 = s.reg 11#5)
    (write : ∀ p, (output s).Contains p → t.mem.canWrite p 1 = true)
    (read : ∀ p, (saved s).Contains p → t.mem.canRead p 1 = true) :
    DataGrants finish t := by
  have atOutput : (Access.write (t.reg 18#5) .double).permitted t.mem = true := by
    rw [dst]
    simpa only [BitVec.add_zero] using write_region _ (output s) r.outputValid write .double 0 (by change 0 + 8 ≤ 8; decide) r.outputAlign (by decide)
  have pub := publish_effect t
  refine finish_grants t atOutput (fun slot member => ?_)
  have index := slot_index_bound slot member
  have al : (saved s).base.toNat % 8 = 0 := by
    rw [saved_base]
    change (s.reg 2#5 - 112#64).toNat % 8 = 0
    rw [BlsFpFromBytes.StandardRISCV64.stack_sub _ (by have := r.room; omega)]
    have := r.stackAlign
    omega
  have address : frameSlotAddress 144 (published t) slot = frameSlotAddress 144 t slot := by
    simp only [frameSlotAddress, pub.stack]
  rw [address, saved_slot_address sp]
  exact read_region _ (saved s) (saved_valid r) (fun p hit => by
    rw [pub.memory]
    exact canRead_write64 _ _ _ _ _ (read p hit)) .double _ (by change 8 * slot.index + 8 ≤ 104; omega)
    al (by change (8 * slot.index) % 8 = 0; omega)

structure Result (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  saved : ∀ slot ∈ frameSlots, t.reg slot.register = s.reg slot.register
  gp : t.reg 3#5 = s.reg 3#5
  tp : t.reg 4#5 = s.reg 4#5
  status : t.reg 10#5 = 0#64
  flag : t.mem.read64 (output s).base = reference (callerBytes s)
  frame : ∀ p, (scopeAt base s).protected p → ¬(scopeAt base s).exclusive p → t.mem.cells p = s.mem.cells p

theorem close {base : Addr} {s u : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {tick : Nat} {m n : Machine} {events : List (List Access)} (r : Resources base s)
    (path : Path (scopeAt base s) env tick m s events n u)
    (pc : u.pc = base + 36#64) (sp : u.reg 2#5 = s.reg 2#5 - 256#64)
    (dst : u.reg 18#5 = s.reg 11#5) (saved : Saved s u)
    (gp : u.reg 3#5 = s.reg 3#5) (tp : u.reg 4#5 = s.reg 4#5)
    (status : u.reg 10#5 = BlsKeyValidatePoint.status (callerBytes s))
    (board : ScalarBoard n) :
    ∃ f t, Path (scopeAt base s) env (tick + events.length) n u (observations finish u) f t ∧ Result base s t := by
  have align : base.toNat % 2 = 0 := by have := r.aligned; omega
  have placed := r.wrapperAt env (fun p hit =>
    path.frame p (.inl (.inl hit)) (fun w => r.separated p w (.inl hit)))
  have grantsOut p (hit : (output s).Contains p) : u.mem.canWrite p 1 = true :=
    (path.run.grants p (.inr (.inr hit))).1.trans (r.writeOutput p hit)
  have grantsSaved p (hit : (RISCV64.saved s).Contains p) : u.mem.canRead p 1 = true :=
    (path.run.grants p (.inr (.inl (saved_inside r hit)))).2 (r.readStack p (saved_inside r hit))
  let v := view (scopeAt base s) u
  have localOut p (hit : (output s).Contains p) : v.mem.canWrite p 1 = true := by
    rw [show v.mem = _ from view_mem _ _]
    rw [restricted_write (n := 1) (fun j hj => by
      have zero : j = 0 := by omega
      simpa [zero] using (show (scopeAt base s).exclusive p from .inr hit))]
    exact grantsOut p hit
  have localSaved p (hit : (RISCV64.saved s).Contains p) : v.mem.canRead p 1 = true :=
    BlsG1Uncompress.RISCV64.view_read_byte (.inr (.inl (saved_inside r hit))) (grantsSaved p hit)
  obtain ⟨f,t,run,state,sys,agree,owned⟩ := retire_ambient_fragment fragments.2.2 pc align placed
    (finish_permissions r sp dst grantsOut grantsSaved) (finish_permissions (t := v) r sp dst localOut localSaved)
    (finish_public (s := v) (t := u) rfl (view_register _ _ _) (view_register _ _ _)) r.ram board path.state
  let stopped := runDecoded finish u
  have finished : Path (scopeAt base s) env (tick + events.length) n u (observations finish u) f t := ⟨run,state,sys,owned⟩
  have final := path.append finished
  have ⟨returned, stack, ret, memory, preserved, gpEnd, tpEnd⟩ := finish_effect u
  have slotsAfter := preserved_slots r dst saved
  have fromRa : (published u).mem.read64 (u.reg 2#5 + 144#64) = s.reg 1#5 :=
    frame_word r slotsAfter sp ⟨0,1#5⟩ (by decide +kernel)
  refine ⟨f,t,finished,⟨?_, ?_, ?_, (native_agree_reg agree _).trans (gpEnd.trans gp),
    (native_agree_reg agree _).trans (tpEnd.trans tp), (native_agree_reg agree _).trans returned, ?_, final.frame⟩⟩
  · exact agree.pc.symm.trans (ret.trans (by rw [fromRa]; exact Crypto.HMACSHA256.RISCV64.aligned_link _ r.link))
  · exact (native_agree_reg agree _).trans (stack.trans (by rw [sp]; bv_omega))
  · intro slot member
    exact (native_agree_reg agree _).trans ((preserved slot member).trans (frame_word r slotsAfter sp slot member))
  · have same := read64_eq_of_cells (m := t.mem) (n := stopped.mem) (output s).base (fun j =>
      (agree.memory _ (.inr (.inr (caller_region_contains_offset (output s) r.outputValid j.val j.isLt)))).symm)
    rw [same, show stopped.mem = _ from memory, (publish_effect u).memory, dst,
      show s.reg 11#5 = (output s).base from rfl, BlsG1Add.ARM64.word_store_same, flagWord, status, of_point_status]

end Crypto.BlsKeyValidate.RISCV64
