import Proofs.Ed25519FePow.X86FreshStore

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (restoreSlot popInstruction pop_step returnSlots returnCode releaseFrame release_step
  restoredState restored_stack_and_link restored_status restored_live restored_register savedBase savedOffset)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted data_grants_append caller_leave_execution loaded)
open Crypto.X86_64 (Event savedReg)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)

def cleared (s : Cpu) := step successStatus s
def returned (s : Cpu) := execute powerRestore (cleared s)

theorem cleared_effect (s : Cpu) (live : s.ms = none) :
    (cleared s).regs = s.regs.set .rax 0#64 ∧ (cleared s).rip = s.rip + 2#64 ∧
      (cleared s).mem = s.mem ∧ (cleared s).ms = none := by
  exact ⟨by
    unfold cleared successStatus
    rw [step_xor_reg_reg .d _ _ live]
    simp [Cpu.getReg, Cpu.setReg, Value.writeView, Value.trunc], by
    unfold cleared successStatus
    rw [step_xor_reg_reg .d _ _ live]
    exact ⟨rfl, rfl, live⟩⟩

private theorem pops_granted (slots : List (GPR × Nat)) (a : Authority) (s : Cpu) (live : s.ms = none)
    (safe : ∀ item ∈ slots, item.1 ≠ .rsp)
    (permissions : ∀ j < slots.length + 1, DataPermitted a ⟨false, s.regs.get .rsp + BitVec.ofNat 64 (8*j), 8⟩) :
    DataGrants a (slots.map popInstruction ++ [⟨.ret, 1⟩]) s := by
  induction slots generalizing s with
  | nil =>
    refine ⟨⟨[⟨false, s.regs.get .rsp, 8⟩], rfl, ?_⟩, trivial⟩
    intro access hit
    obtain rfl := List.mem_singleton.mp hit
    have ok := permissions 0 (by simp)
    simpa [BitVec.add_zero] using ok
  | cons slot tail ih =>
    let read : DataAccess := ⟨false, s.regs.get .rsp, 8⟩
    refine ⟨⟨[read], rfl, ?_⟩, ?_⟩
    · intro access hit
      obtain rfl := List.mem_singleton.mp hit
      have ok := permissions 0 (by simp)
      simpa [read, BitVec.add_zero] using ok
    · rw [pop_step s slot live]
      refine ih _ live (fun item here => safe item (List.mem_cons_of_mem _ here)) ?_
      intro j fits
      have rest := permissions (j+1) (by simp at fits ⊢; omega)
      have reg : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
        rw [restoreSlot, Regs.get_set_ne _ _ _ _ (safe slot List.mem_cons_self), Regs.get_set_same]
      rw [reg, BitVec.add_assoc]
      change DataPermitted a ⟨false, s.regs.get .rsp + (BitVec.ofNat 64 8 + BitVec.ofNat 64 (8*j)), 8⟩
      rw [← BitVec.ofNat_add, Nat.add_comm 8, ← Nat.mul_succ]
      exact rest

private theorem restore_grants {base : Val} (c : Call base) (s : Cpu) (live : s.ms = none)
    (stack : s.regs.get .rsp = localStack c.cpu) : DataGrants c.auth powerRestore s := by
  unfold powerRestore returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step s 104#64 4 live]
  refine pops_granted returnSlots c.auth _ live ?_ ?_
  · intro item here
    simp [returnSlots] at here
    rcases here with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro j fits
    change j < 7 at fits
    have addr : (releaseFrame s 104#64 4).regs.get .rsp + BitVec.ofNat 64 (8*j) =
        (stackArea c.cpu).base + BitVec.ofNat 64 (184+8*j) := by
      rw [releaseFrame, Regs.get_set_same, stack, localStack, BitVec.add_assoc, BitVec.add_assoc]
      change _ + (BitVec.ofNat 64 80 + (BitVec.ofNat 64 104 + BitVec.ofNat 64 (8*j))) = _
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc]
    rw [addr]
    by_cases ret : j = 6
    · subst j
      rw [stackAddress 232 0 (by decide), BitVec.sub_zero]
      intro p hit
      obtain ⟨i, within, rfl⟩ := hit
      change i < 8 at within
      have here := caller_region_contains_offset _ c.returnValid i within
      exact ⟨c.dataPC _ (.inl (.inr (.inr (.inl here)))), c.returnRead _ here⟩
    · exact c.stackData false _ 8 (by omega)

def returnEvents (s : Cpu) : List Event :=
  publicEvents [successStatus] s ++ publicEvents powerRestore (cleared s)

structure ReturnResult {base : Val} (c : Call base) (s t : Cpu) : Prop where
  observed : LinkedReplay base c.auth s (returnEvents s) t
  live : t.ms = none
  pc : t.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  sp : t.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  status : t.regs.get .rax = 0#64
  preserves : ∀ i : Fin 6, t.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  memory : t.mem = s.mem

theorem ReturnResult.path {base : Val} {c : Call base} {s t : Cpu} (h : ReturnResult c s t) :
    Path base c.auth s t := ⟨_, h.observed⟩

theorem run_return {base : Val} (c : Call base) (s : Cpu)
    (pc : s.rip = base + 239#64) (live : s.ms = none) (text : loaded instructions base s)
    (sp : s.regs.get .rsp = localStack c.cpu)
    (link : s.mem.readSize .q (c.cpu.regs.get .rsp) = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp))
    (slots : ∀ i : Fin 6, s.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) =
      c.cpu.regs.get (savedReg i)) :
    ReturnResult c s (returned s) := by
  let q := cleared s
  obtain ⟨regs, qpc, mem, awake⟩ := cleared_effect s live
  have clearPath : LinkedReplay base c.auth s (publicEvents [successStatus] s) q :=
    fragment_observed (off := 239) (ops := [successStatus]) (by decide +kernel)
      pc text c.wrapperCode ⟨⟨[], rfl, by simp⟩, trivial⟩ awake
  have stack : q.regs.get .rsp = localStack c.cpu := by
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), sp]
  have released : q.regs.get .rsp + 104#64 = savedBase c.cpu := by
    rw [stack, localStack, BitVec.add_assoc]
    exact stackAddress 184 48 (by decide)
  have address : q.regs.get .rsp + 104#64 + 48#64 = c.cpu.regs.get .rsp := by
    rw [released, savedBase, BitVec.sub_add_cancel]
  have calleeTarget : canonical (q.mem.readSize .q (q.regs.get .rsp + 104#64 + 48#64)) = true := by
    rw [mem, address, link]
    exact c.returnPC
  have done : returned s = restoredState q 104#64 4 := caller_leave_execution q _ _ awake calleeTarget
  have finishPC : q.rip = base + 241#64 := by
    change (cleared s).rip = _
    rw [qpc, pc, BitVec.add_assoc]
    rfl
  have returnLive : (returned s).ms = none := by rw [done, restored_live]; exact awake
  have remaining : LinkedReplay base c.auth q (publicEvents powerRestore q) (returned s) :=
    fragment_observed (off := 241) (ops := powerRestore) (by decide +kernel) finishPC
      ((show Path base c.auth s q from ⟨_, clearPath⟩).keepsCode c.wrapperCode text) c.wrapperCode (restore_grants c q awake stack)
      returnLive
  have root := clearPath.append remaining
  have terminal := restored_stack_and_link q 104#64 4
  refine ⟨root, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [done, restored_live]
    exact awake
  · rw [done, terminal.2.1, mem, address, link]
  · rw [done, terminal.1, released, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · rw [done, restored_status, regs, Regs.get_set_same]
  · intro i
    rw [done, restored_register, released, mem]
    exact slots i
  · rw [done, terminal.2.2, mem]

private theorem pops_events_eq (slots : List (GPR × Nat)) {s t : Cpu} (sl : s.ms = none) (tl : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (safe : ∀ item ∈ slots, item.1 ≠ .rsp) :
    publicEvents (slots.map popInstruction ++ [⟨.ret, 1⟩]) s =
      publicEvents (slots.map popInstruction ++ [⟨.ret, 1⟩]) t := by
  induction slots generalizing s t with
  | nil =>
    change ([(s.rip, ⟨.ret, 1⟩, [⟨false, s.regs.get .rsp, 8⟩])] : List Event) =
      [(t.rip, ⟨.ret, 1⟩, [⟨false, t.regs.get .rsp, 8⟩])]
    rw [pc, sp]
  | cons slot tail ih =>
    have a := pop_step s slot sl
    have b := pop_step t slot tl
    have afterPC : (restoreSlot s slot).rip = (restoreSlot t slot).rip := by simp only [restoreSlot, pc]
    have other := safe slot List.mem_cons_self
    have afterSP : (restoreSlot s slot).regs.get .rsp = (restoreSlot t slot).regs.get .rsp := by
      simp only [restoreSlot, Regs.get_set_ne _ _ _ _ other, Regs.get_set_same, sp]
    have rest := ih (s := restoreSlot s slot) (t := restoreSlot t slot) sl tl afterPC afterSP
      (fun item present => safe item (List.mem_cons_of_mem _ present))
    change (s.rip, popInstruction slot, [⟨false, s.regs.get .rsp, 8⟩]) ::
        publicEvents (tail.map popInstruction ++ [⟨.ret, 1⟩]) (step (popInstruction slot) s) =
      (t.rip, popInstruction slot, [⟨false, t.regs.get .rsp, 8⟩]) ::
        publicEvents (tail.map popInstruction ++ [⟨.ret, 1⟩]) (step (popInstruction slot) t)
    rw [pc, sp, a, b, rest]

private theorem restore_events_eq {s t : Cpu} (sl : s.ms = none) (tl : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    publicEvents powerRestore s = publicEvents powerRestore t := by
  have afterPC : (releaseFrame s 104#64 4).rip = (releaseFrame t 104#64 4).rip := by
    simp only [releaseFrame, pc]
  have afterSP : (releaseFrame s 104#64 4).regs.get .rsp = (releaseFrame t 104#64 4).regs.get .rsp := by
    simp only [releaseFrame, Regs.get_set_same, sp]
  have rest := pops_events_eq returnSlots (s := releaseFrame s 104#64 4) (t := releaseFrame t 104#64 4)
    sl tl afterPC afterSP (fun item present => by
      simp [returnSlots] at present
      rcases present with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  simp only [powerRestore, returnCode, List.cons_append, publicEvents, pc, release_step _ _ _ sl, release_step _ _ _ tl, rest]
  rfl

theorem return_events_length (s : Cpu) : (returnEvents s).length = 9 := by
  simp only [returnEvents, List.length_append, publicEvents_length]
  decide +kernel

theorem return_events_eq {s t : Cpu} (sl : s.ms = none) (tl : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    returnEvents s = returnEvents t := by
  have a := cleared_effect s sl
  have b := cleared_effect t tl
  have clearPC : (cleared s).rip = (cleared t).rip := by rw [a.2.1, b.2.1, pc]
  have clearSP : (cleared s).regs.get .rsp = (cleared t).regs.get .rsp := by
    simp only [a.1, b.1, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), sp]
  simp only [returnEvents, restore_events_eq a.2.2.2 b.2.2.2 clearPC clearSP, publicEvents, pc]
  rfl

end Crypto.Ed25519.FePow.X86_64
