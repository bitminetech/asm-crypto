import Proofs.BlsFp12Frobenius.RISCVPlatform

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave frameSlotAddress savedOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Mul.RISCV64 (ReadWindow WriteWindow)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

def spillOps (slots : List FrameSlot) : List Op :=
  slots.map (fun slot => scalarOp (.store .double slot.register 2#5 (savedOffset 96 slot)) 2)

def reloadOps (slots : List FrameSlot) : List Op :=
  slots.map (fun slot => scalarOp (.load .double slot.register 2#5 (savedOffset 96 slot)) 2)

def reserve : Op := scalarOp (.addi 2#5 2#5 (-208#64)) 2
def release : Op := scalarOp (.addi 2#5 2#5 208#64) 2

def captureArgs : List Op :=
  [scalarOp (.add 9 0 10) 2, scalarOp (.add 18 0 11) 2, scalarOp (.auipc 19 0x6000) 4,
   scalarOp (.addi 19 19 144) 4, scalarOp (.addi 20 0 0) 2]

private theorem slot_offset (slot : FrameSlot) (h : slot ∈ frameSlots) : slot.index < 13 := by
  have candidates : frameSlots.all (fun s => decide (s.index < 13)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp candidates slot h)

private theorem kept_stack (slot : FrameSlot) (h : slot ∈ frameSlots) :
    (scalarOp (.load .double slot.register 2#5 (savedOffset 96 slot)) 2).keeps 2#5 = true := by
  exact List.all_eq_true.mp (show frameSlots.all (fun slot =>
    (scalarOp (.load .double slot.register 2#5 (savedOffset 96 slot)) 2).keeps 2#5) = true by decide +kernel) slot h

theorem spills_granted (slots : List FrameSlot) (s : CPU)
    (write : ∀ slot ∈ slots, (Access.write (frameSlotAddress 96 s slot) .double).permitted s.mem = true) :
    DataGrants (spillOps slots) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot tail ih =>
    let op := scalarOp (.store .double slot.register 2#5 (savedOffset 96 slot)) 2
    have sp : (op.step s).reg 2#5 = s.reg 2#5 := rfl
    refine ⟨?_, ih (op.step s) ?_⟩
    · change ((Access.write (frameSlotAddress 96 s slot) .double).permitted s.mem && true) = true
      rw [Bool.and_true]
      exact write slot List.mem_cons_self
    intro part present
    have onEntry := write part (List.mem_cons_of_mem _ present)
    change (Access.write ((op.step s).reg 2#5 + _) .double).permitted (op.step s).mem = true
    rw [sp]
    have same := allPerm_eq_of_perm (op.permissions s) (fun p => p.w && !p.x)
      (frameSlotAddress 96 s part) 8
    change (((frameSlotAddress 96 s part).toNat % 8 == 0) && (op.step s).mem.canWrite (frameSlotAddress 96 s part) 8) = true
    rw [show (op.step s).mem.canWrite _ 8 = s.mem.canWrite _ 8 from same]
    exact onEntry

theorem reloads_granted (slots : List FrameSlot) (s : CPU)
    (member : ∀ slot ∈ slots, slot ∈ frameSlots)
    (read : ∀ slot ∈ slots, (Access.read (frameSlotAddress 96 s slot) .double).permitted s.mem = true) :
    DataGrants (reloadOps slots) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot tail ih =>
    let op := scalarOp (.load .double slot.register 2#5 (savedOffset 96 slot)) 2
    have same := op.keeps_reg s 2#5 (kept_stack slot (member slot List.mem_cons_self))
    refine ⟨?_, ih (op.step s) (fun p hp => member p (List.mem_cons_of_mem _ hp)) ?_⟩
    · change ((Access.read (frameSlotAddress 96 s slot) .double).permitted s.mem && true) = true
      rw [Bool.and_true]
      exact read slot List.mem_cons_self
    intro part present
    change (Access.read ((op.step s).reg 2#5 + _) .double).permitted (op.step s).mem = true
    rw [same]
    exact read part (List.mem_cons_of_mem _ present)

private theorem saved_address {base : Addr} (c : Invocation base) (s : CPU)
    (sp : s.reg 2#5 = scratch c.cpu) (slot : FrameSlot) :
    frameSlotAddress 96 s slot = (spill c.cpu).base + BitVec.ofNat 64 (8 * slot.index) := by
  rw [frameSlotAddress, sp, spill_base, savedOffset, BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  unfold scratch
  bv_omega

private theorem spill_aligned {base : Addr} (c : Invocation base) : (spill c.cpu).base.toNat % 8 = 0 := by
  have aligned : (c.cpu.reg 2#5).toNat % 8 = 0 := by
    rw [← Nat.mod_mod_of_dvd (c.cpu.reg 2#5).toNat (by decide : 8 ∣ 16), c.stackAligned]
  rw [spill_base, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, aligned]
  decide

theorem capture_grants {base : Addr} (c : Invocation base) : DataGrants capture c.cpu := by
  let enter := reserve.step c.cpu
  have sp : enter.reg 2#5 = scratch c.cpu := by
    change (((c.cpu.advance 2).put 2#5 (c.cpu.reg 2#5 + (-208#64))).reg 2#5) = _
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, scratch, BitVec.sub_eq_add_neg]
  have mem : enter.mem = c.cpu.mem := rfl
  have form : capture = reserve :: (spillOps frameSlots ++ captureArgs) := by decide +kernel
  rw [form]
  change (true = true) ∧ DataGrants (spillOps frameSlots ++ captureArgs) enter
  rw [grants_append]
  refine ⟨rfl, spills_granted _ _ ?_, no_data _ _ ?_⟩
  · intro slot h
    rw [saved_address c enter sp, mem]
    have fit := slot_offset slot h
    exact (Path.nil c.cpu).write_window c (spill_valid c) (fun p hp => c.stackWrite p (spill_inside c p hp))
      (spill_aligned c) _ (by omega) (by change 8*slot.index + 8 ≤ 104; omega)
  · intro i h t
    simp only [captureArgs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem leave_grants {base : Addr} (c : Invocation base) {s : CPU} {past} (prior : Path base c.cpu past s)
    (sp : s.reg 2#5 = scratch c.cpu) : DataGrants leave s := by
  change DataGrants (reloadOps frameSlots ++ [release, scalarOp .ret 2]) s
  rw [grants_append]
  refine ⟨reloads_granted _ _ (fun _ h => h) ?_, no_data _ _ ?_⟩
  · intro slot h
    rw [saved_address c s sp]
    have fit := slot_offset slot h
    exact prior.read_window c (spill_valid c) (fun p hp => c.stackRead p (spill_inside c p hp))
      (spill_aligned c) _ (by omega) (by change 8*slot.index + 8 ≤ 104; omega)
  · intro i h t
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl

end Crypto.BlsFp12Frobenius.RISCV64
