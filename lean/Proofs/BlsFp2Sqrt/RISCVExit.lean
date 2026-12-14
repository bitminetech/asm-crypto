import Proofs.BlsFp2Sqrt.RISCVRootStage
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.BlsFp2Sqrt.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

open Crypto.RISCV64 (Addr CPU Reg Access reg_put reg_advance memory_put memory_advance pc_put pc_advance)
open Crypto.Baseline (Region)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_core observations_append
  data_grants_append run_keeps_register linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (scalar callerEnter callerLeave caller_enter_saved caller_return_slot
  caller_return_stack caller_return_pc caller_return_memory frameSlotAddress savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_mem frameSlot_index aligned_link)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.BlsFp2Inverse.RISCV64 (range_read)

def statusInstructions (success : Bool) : List Op :=
  if success then [addImmediate 10 0 0#64 2, .core (scalar (.jump 4#64) 2)]
  else [addImmediate 10 0 10#64 2]

def statusOffset (success : Bool) : Nat := if success then 324 else 328

private theorem status_code (success : Bool) :
    checkFragment riscvInstructions (statusOffset success) (statusInstructions success) = true := by
  cases success <;> decide +kernel

structure StatusReady {base : Addr} (c : Invocation base) (s out : CPU) : Prop where
  pc : out.pc = base+330#64
  ctx : Context c out
  stack : out.reg 2#5 = (workArea c.cpu).base
  memory : out.mem = s.mem
  code : out.reg 10#5 = if accepted c.cpu then 0#64 else 10#64

private theorem status_jump (s : CPU) :
    (Op.core (scalar (.jump 4#64) 2)).step s = {s with pc := s.pc+4#64} := rfl

private theorem status_state (success : Bool) (s : CPU) :
    let t := runDecoded (statusInstructions success) s
    t.pc = s.pc + BitVec.ofNat 64 (if success then 6 else 2) ∧ t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧
      t.reg 10#5 = if success then 0#64 else 10#64 := by
  have imm (v : Addr) : (addImmediate 10 0 v 2).step s = (s.advance 2).put 10 v := by
    rw [step_addi, Crypto.RISCV64.reg_zero]
    exact congrArg ((s.advance 2).put 10) (BitVec.zero_add _)
  cases success
  · change let t := (addImmediate 10 0 10#64 2).step s
      t.pc = s.pc+2#64 ∧ t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.reg 10#5 = 10#64
    rw [imm]
    simp [reg_put,reg_advance,memory_put,memory_advance,pc_put,pc_advance]
  · change let t := (Op.core (scalar (.jump 4#64) 2)).step ((addImmediate 10 0 0#64 2).step s)
      t.pc = s.pc+6#64 ∧ t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.reg 10#5 = 0#64
    rw [imm,status_jump]
    refine ⟨?_,rfl,?_⟩
    · change s.pc+2#64+4#64 = _
      rw [BitVec.add_assoc]; rfl
    · change ((s.advance 2).put 10 0#64).reg 2#5 = s.reg 2#5 ∧ ((s.advance 2).put 10 0#64).reg 10#5 = 0#64
      simp [reg_put,reg_advance]

theorem set_status {base : Addr} {c : Invocation base} {s t : CPU} (before : BeforeExit c s t) :
    let out := runDecoded (statusInstructions (accepted c.cpu)) t
    Native c t (observations (statusInstructions (accepted c.cpu)) t) out ∧ StatusReady c t out := by
  have location : t.pc = base+BitVec.ofNat 64 (statusOffset (accepted c.cpu)) := by
    rw [before.pc]
    cases accepted c.cpu <;> rfl
  have granted : DataGrants (statusInstructions (accepted c.cpu)) t := by
    cases accepted c.cpu
    · exact ⟨rfl,trivial⟩
    · exact ⟨rfl,rfl,trivial⟩
  have run := fragment_replay (status_code (accepted c.cpu)) location (before.ctx.mapped.encoded .wrapper)
    (before.ctx.mapped.grants c .wrapper) granted
  have target := status_state (accepted c.cpu) t
  have arrived : (runDecoded (statusInstructions (accepted c.cpu)) t).pc = base+330#64 := by
    rw [target.1, location, BitVec.add_assoc]
    cases accepted c.cpu <;> rfl
  exact ⟨.segment (i := .wrapper) before.ctx.mapped before.ctx.scopePermissions wrapper_sail run,
    ⟨arrived, before.ctx.advance run, target.2.2.1.trans before.stack, target.2.1, target.2.2.2⟩⟩

def restoreBody : List Op := (callerLeave 192).map .core

theorem restore_code : checkFragment riscvInstructions 330 restoreBody = true := by decide +kernel

def saveArea (s : CPU) : Region := regionSlice (frame s) 1312 104

theorem save_address (s : CPU) : (saveArea s).base = (workArea s).base+192#64 := by
  change (frame s).base+1312#64 = (frame s).base+1120#64+192#64
  rw [BitVec.add_assoc]; rfl

private theorem save_window {base : Addr} (c : Invocation base) : BlsFpPow.RISCV64.Standard.Window (saveArea c.cpu) := by
  have stack := slot_window c 0
  have aligned : (saveArea c.cpu).base.toNat % 8 = 0 := by
    rw [save_address, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod]
    have : (workArea c.cpu).base.toNat % 8 = 0 := stack.aligned
    rw [this]; decide
  exact ⟨regionSlice_valid _ _ _ (frame_valid c) (by change 1312+104 ≤ 1424; decide), aligned,
    c.stackRAM.offset (k := 1312) (size := 104) (by decide) (by decide)⟩

theorem saved_inside {base : Addr} (c : Invocation base) (p : Addr) (h : (saveArea c.cpu).Contains p) :
    (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1312+104 ≤ 1424; decide) p h

theorem saved_child_disjoint {base : Addr} (c : Invocation base) :
    (childFrame c.cpu).Disjoint (saveArea c.cpu) :=
  Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
    (by change 0+1120 ≤ 1312; decide) (by change 1312+104 ≤ 1424; decide)

theorem saved_slot_disjoint {base : Addr} (c : Invocation base) (j : Fin 4) :
    (slot c.cpu j).Disjoint (saveArea c.cpu) :=
  Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
    (by have := j.isLt; change 1120 + 48 * Fin.val j + 48 ≤ 1312; omega)
    (by change 1312+104 ≤ 1424; decide)

theorem saved_base {base : Addr} (c : Invocation base) :
    (saveArea c.cpu).base = Crypto.Poly1305.RISCV64.savedBase c.cpu := by
  change c.cpu.reg 2 - 1424#64 + 1312#64 = c.cpu.reg 2#5 -112#64
  bv_omega

private theorem captured_word {base : Addr} (c : Invocation base) (j : Fin 13) :
    (runDecoded capture c.cpu).mem.read64 ((saveArea c.cpu).base+BitVec.ofNat 64 (8 * Fin.val j)) =
      c.cpu.reg (frameSlot j.val).register := by
  have captureCode : capture = (callerEnter 192).map .core ++ captureTail := by decide +kernel
  rw [captureCode, Crypto.AES128CTR.RISCV64.run_append, run_core, saved_base]
  have suffix (s : CPU) : (runDecoded captureTail s).mem = s.mem := rfl
  rw [suffix]
  exact caller_enter_saved c.cpu 192 j

theorem output_preserves_save {base : Addr} {c : Invocation base} {s t : CPU} (read : RootComputed c s)
    (path : BeforeExit c s t) : ReadSame t.mem (runDecoded capture c.cpu).mem (saveArea c.cpu) := by
  intro p h
  exact (path.frame p (fun w => c.stackOutput p ⟨saved_inside c p h,w⟩)).trans
    (read.memory.frame p (fun child => saved_child_disjoint c p ⟨child,h⟩) (fun j slot => saved_slot_disjoint c j p ⟨slot,h⟩))

private theorem reload_window {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s)
    (sp : s.reg 2#5 = (workArea c.cpu).base) (i : Fin 13) :
    (Access.read (frameSlotAddress 192 s (frameSlot i.val)) .double).permitted s.mem = true := by
  have atSaved : frameSlotAddress 192 s (frameSlot i.val) = (saveArea c.cpu).base+BitVec.ofNat 64 (8 * i.val) := by
    rw [frameSlotAddress,savedOffset,frameSlot_index,sp,BitVec.ofNat_add,← BitVec.add_assoc,save_address]
  have w := save_window c
  rw [atSaved]
  exact range_read w.extent w.aligned (fun p h => ctx.canRead p (c.readStack p (saved_inside c p h)))
    (8 * i.val) (by omega) (by have := i.isLt; change 8 * i.val+8 ≤ 104; omega)

private theorem reload_grants (s : CPU) (slots : List Crypto.HMACSHA256.RISCV64.FrameSlot)
    (available : ∀ slot ∈ slots, (Access.read (frameSlotAddress 192 s slot) .double).permitted s.mem = true)
    (notStack : ∀ slot ∈ slots, slot.register ≠ 2#5) :
    DataGrants (slots.map (fun slot => .core (scalar (.load .double slot.register 2#5 (savedOffset 192 slot)) 2))) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons first rest ih =>
    let op : Op := .core (scalar (.load .double first.register 2#5 (savedOffset 192 first)) 2)
    refine ⟨?_,ih (op.step s) ?_ (fun slot h => notStack slot (List.mem_cons_of_mem _ h))⟩
    · change ((Access.read (frameSlotAddress 192 s first) .double).permitted s.mem && true) = true
      rw [Bool.and_true]; exact available first List.mem_cons_self
    · intro slot h
      have keep : (op.step s).reg 2#5 = s.reg 2#5 := by
        change ((s.advance 2).put first.register (s.mem.read64 (frameSlotAddress 192 s first))).reg 2#5 = _
        rw [reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0), if_neg (Ne.symm (notStack first List.mem_cons_self)), reg_advance]
      rw [frameSlotAddress, keep]
      exact op.permitted_after s _ (available slot (List.mem_cons_of_mem _ h))

theorem restore_run {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s)
    (pc : s.pc = base+330#64) (sp : s.reg 2#5 = (workArea c.cpu).base) :
    Replay riscvInstructions base s (observations restoreBody s) (runDecoded restoreBody s) := by
  have indexed : frameSlots = (List.range 13).map frameSlot := by decide +kernel
  have grants : DataGrants restoreBody s := by
    unfold restoreBody callerLeave
    rw [List.map_append, List.map_map, data_grants_append]
    refine ⟨reload_grants _ _ ?_ (fun slot h => (Crypto.Poly1305.RISCV64.frame_slot_registers slot h).2),
      ⟨rfl,rfl,trivial⟩⟩
    intro slot hit
    rw [indexed] at hit
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hit
    exact reload_window ctx sp ⟨i,List.mem_range.mp hi⟩
  exact fragment_replay restore_code pc (ctx.mapped.encoded .wrapper) (ctx.mapped.grants c .wrapper) grants

theorem restored_contract {base : Addr} {c : Invocation base} {s : CPU} (sp : s.reg 2#5 = (workArea c.cpu).base)
    (same : ReadSame s.mem (runDecoded capture c.cpu).mem (saveArea c.cpu)) :
    let out := runDecoded restoreBody s
    out.pc = c.cpu.reg 1#5 ∧ out.reg 2#5 = c.cpu.reg 2#5 ∧ out.mem = s.mem ∧ out.reg 10#5 = s.reg 10#5 ∧
      ∀ j : Fin 13, out.reg (frameSlot j.val).register = c.cpu.reg (frameSlot j.val).register := by
  have word (i : Fin 13) : s.mem.read64 (frameSlotAddress 192 s (frameSlot i.val)) =
      c.cpu.reg (frameSlot i.val).register := by
    rw [frameSlotAddress,savedOffset,frameSlot_index,sp,BitVec.ofNat_add,← BitVec.add_assoc,← save_address]
    rw [same.word (save_window c).extent _ (by have := i.isLt; change 8 * i.val+8 ≤ 104; omega)]
    exact captured_word c i
  have stack : (runDecoded restoreBody s).reg 2#5 = c.cpu.reg 2#5 := by
    rw [restoreBody, run_core, caller_return_stack, sp, work_address]
    exact BitVec.sub_add_cancel _ _
  have link : (runDecoded restoreBody s).pc = c.cpu.reg 1#5 := by
    rw [restoreBody, run_core, caller_return_pc]
    have original : s.mem.read64 (s.reg 2#5+192#64) = c.cpu.reg 1#5 := word 0
    rw [original]
    exact aligned_link _ c.alignedReturn
  exact ⟨link,stack,by rw [restoreBody,run_core,caller_return_memory],
    run_keeps_register _ _ _ (by decide +kernel), fun j => by
      rw [restoreBody,run_core,caller_return_slot _ _ _ (frameSlot_mem j)]
      exact word j⟩

end Crypto.BlsFp2Sqrt.RISCV64
