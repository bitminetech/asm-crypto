import Proofs.BlsG2Compress.X86ADXEmit
import Proofs.BlsG2Compress.X86ADXLeaves
import Proofs.BlsG2Compress.X86ADXFinish

namespace Crypto.BlsG2Compress.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (returnSlots returnCode releaseFrame release_step
  popInstruction pop_step restoreSlot pushedMemory)
open Crypto.AES128CTR.X86_64 (observations ctrAccesses caller_return_public)

private def loadSign := loadWord .rax .rsp 192 8
private def shiftFlags : Instr := ⟨.shift .shl .d (.reg .rax) (.imm8 5), 3⟩
private def mergeFlags : Instr := ⟨.bin .or .d (.reg .rax) (.reg .r12), 3⟩
private def storeFlags : Instr := ⟨.bin .or .b (.mem (fromReg .rbp)) (.reg .rax), 3⟩

def flagOperands (s : Cpu) : Cpu := step mergeFlags (step shiftFlags (step loadSign s))

private theorem emit_cursors (s : Cpu) (live : s.ms = none) :
    (step loadSign s).rip = s.rip+8#64 ∧
    (step shiftFlags (step loadSign s)).rip = s.rip+11#64 ∧
    (flagOperands s).rip = s.rip+14#64 ∧ (flagOperands s).regs.get .rbp = s.regs.get .rbp := by
  let loaded := step loadSign s
  let shifted := step shiftFlags loaded
  have load := load_word_effect s .rax .rsp 192 8 live
  have state : loaded.ms = none := (congrArg Cpu.ms load).trans live
  have moved : shifted.rip = loaded.rip + 3#64 := by
    simp (config := {decide := true}) [shifted, shiftFlags, step, Cpu.stopped, state, Cpu.setReg,
      Cpu.setRip, Cpu.setFlags, Flags.shiftCount, Cpu.readOperand, Cpu.writeOperand]
  have shiftedLive : shifted.ms = none := by
    simp (config := {decide := true}) [shifted, shiftFlags, step, Cpu.stopped, state, Cpu.setReg,
      Cpu.setRip, Cpu.setFlags, Flags.shiftCount, Cpu.readOperand, Cpu.writeOperand]
  have dst : shifted.regs.get .rbp = s.regs.get .rbp := by
    simp (config := {decide := true}) [shifted, shiftFlags, step, Cpu.stopped, state, Cpu.setReg,
      Cpu.setRip, Cpu.setFlags, Flags.shiftCount, Cpu.readOperand, Cpu.writeOperand, Regs.get_set_ne]
    rw [show loaded.regs = _ from congrArg Cpu.regs load, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbp)]
  have joined : flagOperands s = step ⟨.bin .or .d (.reg .rax) (.reg .r12), 3⟩ shifted := rfl
  have pl : loaded.rip = s.rip + 8#64 := congrArg Cpu.rip load
  change loaded.rip = _ ∧ shifted.rip = _ ∧ _
  refine ⟨pl, by rw [moved, pl, BitVec.add_assoc]; rfl, ?_, ?_⟩
  · rw [joined, step_or_reg_reg .d .rax .r12 shiftedLive, moved, pl, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [joined, step_or_reg_reg .d .rax .r12 shiftedLive, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbp)]
    exact dst

def flagEvents (pc sp out : Val) : List Event :=
  [(pc, loadSign, [⟨false, sp+192#64, 8⟩]), (pc+8#64, shiftFlags, []), (pc+11#64, mergeFlags, []),
    (pc+14#64, storeFlags, [⟨false, out, 1⟩, ⟨true, out, 1⟩])]

private theorem flag_reads (s : Cpu) : Crypto.P256.ModAdd.X86_64.dataAccesses s loadSign =
    some [⟨false, stack s+192#64, 8⟩] := by
  simp [loadSign, loadWord, stack, Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, Size.bytes]

private theorem flag_writes (s : Cpu) : Crypto.P256.ModAdd.X86_64.dataAccesses s storeFlags =
    some [⟨false, s.regs.get .rbp, 1⟩, ⟨true, s.regs.get .rbp, 1⟩] := by
  simp [storeFlags, Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, Size.bytes]

theorem emit_events (s : Cpu) (live : s.ms = none) : wrapperEvents emit s = flagEvents s.rip (stack s) (s.regs.get .rbp) := by
  have edges := emit_cursors s live
  change [(s.rip, loadSign, (Crypto.P256.ModAdd.X86_64.dataAccesses s loadSign).getD []),
    ((step loadSign s).rip, shiftFlags, []), ((step shiftFlags (step loadSign s)).rip, mergeFlags, []),
    ((flagOperands s).rip, storeFlags, (Crypto.P256.ModAdd.X86_64.dataAccesses (flagOperands s) storeFlags).getD [])] = _
  rw [flag_reads, flag_writes, edges.1, edges.2.1, edges.2.2.1, edges.2.2.2]
  rfl

private theorem emit_data {base : Val} (c : Invocation base) {s : Cpu} (atStart : Cursor base c.cpu s 191) :
    DataGrants c.authority emit s := by
  change DataGrants c.authority [loadSign, shiftFlags, mergeFlags, storeFlags] s
  refine ⟨⟨_, flag_reads s, ?_⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨_, flag_writes _, ?_⟩, trivial⟩⟩⟩⟩
  · rintro a membership p ⟨i, within, rfl⟩
    obtain rfl := List.mem_singleton.mp membership
    change i < 8 at within
    have addr : stack s + 192#64 = (signArea c.cpu).base := by rw [sign_area_eq, atStart.stack]
    change canonical (stack s + 192#64 + BitVec.ofNat 64 i) = true ∧
      c.authority.readable (stack s + 192#64 + BitVec.ofNat 64 i)
    rw [addr]
    apply c.readFrame
    exact regionSlice_inside _ 1712 8 (frame_valid c) (by change 1712 + 8 ≤ 1784; decide) _
      (caller_region_contains_offset _ (regionSlice_valid _ 1712 8 (frame_valid c) (by change 1712 + 8 ≤ 1784; decide)) _ within)
  · have addr : (flagOperands s).regs.get .rbp = (output c.cpu).base :=
      (emit_cursors s atStart.live).2.2.2.trans atStart.output
    have inOut : (output c.cpu).Contains (output c.cpu).base := by
      simpa only [BitVec.add_zero] using caller_region_contains_offset _ c.validOutput 0 (by decide : 0 < 96)
    intro a seen p h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · obtain ⟨i, within, rfl⟩ := h
      have hi : i = 0 := Nat.lt_one_iff.mp within
      subst i
      simp only [BitVec.add_zero, Bool.false_eq_true, if_false, if_true]
      change canonical ((flagOperands s).regs.get .rbp) = true ∧ c.authority.readable ((flagOperands s).regs.get .rbp)
      rw [addr]
      exact c.readOutput _ inOut
    · obtain ⟨i, within, rfl⟩ := h
      have hi : i = 0 := Nat.lt_one_iff.mp within
      subst i
      simp only [BitVec.add_zero, Bool.false_eq_true, if_false, if_true]
      change canonical ((flagOperands s).regs.get .rbp) = true ∧ c.authority.writable ((flagOperands s).regs.get .rbp)
      rw [addr]
      exact c.writeOutput _ inOut

theorem emit_replay {base : Val} (c : Invocation base) {s : Cpu} (atStart : Cursor base c.cpu s 191)
    (loaded : Crypto.X86_64.FieldReplay.loaded x86ShaInstructions base s) :
    LinkedReplay (leaves base) c.authority s (wrapperEvents emit s) (execute emit s) := by
  obtain ⟨seen, path, _, obs⟩ := wrapper_replay wrapper_fragments.2.1 atStart.pc loaded
    (c.codeRights .wrapper) (emit_data c atStart) (emit_effect s atStart.live).live
  rw [obs] at path
  exact lift_wrapper path

private theorem pop_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (saved : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    (bytes : ∀ i < 8 * (slots.length + 1), canonical (stack s + BitVec.ofNat 64 i) = true ∧
      a.readable (stack s + BitVec.ofNat 64 i)) : DataGrants a (slots.map popInstruction ++ [⟨.ret, 1⟩]) s := by
  have grant (p : Val) (fits : ∀ i < 8, canonical (p + BitVec.ofNat 64 i) = true ∧ a.readable (p + BitVec.ofNat 64 i))
      (ev : DataAccess) (here : ev ∈ [⟨false, p, 8⟩]) (addr : Val) (hit : DataByte ev addr) :
      canonical addr = true ∧ (if ev.write then a.writable addr else a.readable addr) := by
    obtain rfl := List.mem_singleton.mp here
    obtain ⟨i, hi, rfl⟩ := hit
    exact fits i hi
  induction slots generalizing s with
  | nil => exact ⟨⟨_, rfl, grant (stack s) (fun i hi => bytes i (by simpa using hi))⟩, trivial⟩
  | cons slot rest ih =>
    simp only [List.map_cons, List.cons_append, DataGrants]
    refine ⟨⟨_, rfl, grant (stack s) (fun i hi => bytes i (by simp; omega))⟩, ?_⟩
    rw [pop_step _ _ live]
    apply ih (restoreSlot s slot) (by exact live) (fun q h => saved q (List.mem_cons_of_mem _ h))
    intro i hi
    have sp : stack (restoreSlot s slot) = stack s + 8#64 := by
      rw [stack, restoreSlot, Regs.get_set_ne _ _ _ _ (saved slot List.mem_cons_self), Regs.get_set_same]
      rfl
    rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact bytes _ (by simp; omega)

private theorem finish_grants {base : Val} (c : Invocation base) {s : Cpu} (ready : ReturnReady c s) :
    DataGrants c.authority finish s := by
  unfold finish
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [status_effect s ready.cursor.live]
  unfold returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  have live : (statusSet s).ms = none := ready.cursor.live
  rw [release_step (statusSet s) 216#64 7 live]
  apply pop_grants c.authority _ returnSlots (by exact ready.cursor.live) (by decide +kernel)
  intro i fits
  have bound : i < 56 := fits
  have callerRSP : (statusSet s).regs.get .rsp = stack c.cpu - 264#64 := by
    simp only [statusSet, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
    exact ready.cursor.stack
  have here : stack (releaseFrame (statusSet s) 216#64 7) = (savedArea c.cpu).base := by
    rw [stack, releaseFrame, Regs.get_set_same, callerRSP, saved_area_eq]
    change stack c.cpu - 264#64 + 216#64 = stack c.cpu - 48#64
    bv_omega
  rw [here]
  by_cases saved : i < 48
  · exact c.readFrame _ (regionSlice_inside _ 1736 48 (frame_valid c) (by change 1736 + 48 ≤ 1784; decide) _
      (caller_region_contains_offset _ (regionSlice_valid _ 1736 48 (frame_valid c) (by change 1736 + 48 ≤ 1784; decide)) _ saved))
  · have addr : (savedArea c.cpu).base + BitVec.ofNat 64 i = (incoming c.cpu).base + BitVec.ofNat 64 (i - 48) := by
      rw [saved_area_eq]
      change stack c.cpu - 48#64 + BitVec.ofNat 64 i = stack c.cpu + BitVec.ofNat 64 (i - 48)
      have off : BitVec.ofNat 64 i = 48#64 + BitVec.ofNat 64 (i-48) := by
        rw [← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega : 48 ≤ i)]
      rw [off]
      bv_omega
    rw [addr]
    exact c.readReturn _ (caller_region_contains_offset _ c.validReturn _ (by change i - 48 < 8; omega))

theorem finish_replay {base : Val} (c : Invocation base) {s : Cpu} (start : ReturnReady c s)
    (loaded : Crypto.X86_64.FieldReplay.loaded x86ShaInstructions base s) :
    LinkedReplay (leaves base) c.authority s (wrapperEvents finish s) (execute finish s) := by
  obtain ⟨seen, path, _, obs⟩ := wrapper_replay wrapper_fragments.2.2 start.cursor.pc loaded
    (c.codeRights .wrapper) (finish_grants c start) (return_facts c start).live
  rw [obs] at path
  exact lift_wrapper path

private theorem return_agrees (s : Cpu) : wrapperEvents (returnCode 216#64 7) s = observations (returnCode 216#64 7) s := by
  apply observe_agrees
  intro i h q
  have kinds : i ∈ [⟨.bin .add .q (.reg .rsp) (.imm 216#64), 7⟩, popInstruction (.r15, 2),
      popInstruction (.r14, 2), popInstruction (.r13, 2), popInstruction (.r12, 2),
      popInstruction (.rbp, 1), popInstruction (.rbx, 1), ⟨.ret, 1⟩] := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kinds
  rcases kinds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem finish_public {s t : Cpu} (pc : s.rip = t.rip) (sp : stack s = stack t) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents finish s = wrapperEvents finish t := by
  change (s.rip, ⟨.mov .d (.reg .rax) (.imm 0), 5⟩, []) ::
      wrapperEvents (returnCode 216#64 7) (step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ s) =
    (t.rip, ⟨.mov .d (.reg .rax) (.imm 0), 5⟩, []) ::
      wrapperEvents (returnCode 216#64 7) (step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ t)
  rw [status_effect s ls, status_effect t lt, return_agrees, return_agrees, pc]
  have atPC : (statusSet s).rip = (statusSet t).rip := by simp only [statusSet, pc]
  have atStack : (statusSet s).regs.get .rsp = (statusSet t).regs.get .rsp := by
    simp only [statusSet, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
    exact sp
  rw [caller_return_public 216#64 7 atPC atStack (by exact ls) (by exact lt)]

end Crypto.BlsG2Compress.X86_64.ADX
