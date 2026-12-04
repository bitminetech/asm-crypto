import Proofs.X25519.X86OutcomeReplay
import Proofs.X25519.X86PrologueReplay

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event linear)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Poly1305.X86_64
  (DataGrants data_grants_append readWord Readable word_read_permitted operationChecked operation_checked
    execute_append execute_live_before loaded)
open Crypto.HMACSHA256.X86_64
  (returnCode returnSlots popInstruction pop_step restoreSlot releaseFrame release_step readyReturn)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (frame_base_end)

private def releaseCode : List Instr :=
  ⟨.bin .add .q (.reg .rsp) (.imm 520#64), 7⟩ :: returnSlots.map popInstruction

private theorem restore_split : restoreFrame = releaseCode ++ [returnInstr] := rfl

private theorem pop_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (saved : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    (bytes : ∀ i < 8 * (slots.length + 1), Readable a (s.regs.get .rsp + BitVec.ofNat 64 i)) :
    DataGrants a (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil =>
    exact ⟨⟨[readWord (s.regs.get .rsp)], rfl, fun q h => by
      obtain rfl := List.mem_singleton.mp h
      exact word_read_permitted (fun i hi => bytes i (by simpa using hi))⟩, trivial⟩
  | cons slot rest ih =>
    simp only [List.map_cons, List.cons_append, DataGrants]
    refine ⟨⟨[readWord (s.regs.get .rsp)], rfl, fun q h => ?_⟩, ?_⟩
    · obtain rfl := List.mem_singleton.mp h
      exact word_read_permitted (fun i hi => bytes i (by simp; omega))
    · rw [pop_step _ _ live]
      apply ih (restoreSlot s slot) (by exact live) (fun q h => saved q (List.mem_cons_of_mem _ h))
      intro i hi
      have sp : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
        rw [restoreSlot, Regs.get_set_ne _ _ _ _ (saved slot List.mem_cons_self), Regs.get_set_same]
      rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
      exact bytes _ (by simp; omega)

set_option maxRecDepth 8192 in
theorem return_grants {base : Val} (c : Invocation base) (s : Cpu) (awake : s.ms = none)
    (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 568#64) : DataGrants c.authority restoreFrame s := by
  unfold restoreFrame returnCode
  refine ⟨⟨[], rfl, fun _ h => nomatch h⟩, ?_⟩
  rw [release_step _ _ _ awake]
  apply pop_grants _ (releaseFrame s 520#64 7) returnSlots (by exact awake) (by decide +kernel)
  intro i hi
  have bounded : i < 56 := hi
  have location : (releaseFrame s 520#64 7).regs.get .rsp = c.cpu.regs.get .rsp - 48#64 := by
    rw [releaseFrame, Regs.get_set_same, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  by_cases near : i < 48
  · have located : (releaseFrame s 520#64 7).regs.get .rsp + BitVec.ofNat 64 i =
        (allocation c.cpu).base + BitVec.ofNat 64 (728 + i) := by
      rw [location]
      change c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 i =
        c.cpu.regs.get .rsp - 776#64 + BitVec.ofNat 64 (728 + i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      have amount (v : Val) : v - 776#64 + 728#64 = v - 48#64 := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
        rfl
      rw [amount]
    rw [located]
    have allowed := c.stackRights _ (caller_region_contains_offset _ c.allocationValid (728 + i)
      (by change _ < 776; omega))
    exact ⟨allowed.1, allowed.2.1⟩
  · have atLink : (releaseFrame s 520#64 7).regs.get .rsp + BitVec.ofNat 64 i =
        c.cpu.regs.get .rsp + BitVec.ofNat 64 (i - 48) := by
      have parts : BitVec.ofNat 64 i = BitVec.ofNat 64 48 + BitVec.ofNat 64 (i - 48) := by
        rw [← BitVec.ofNat_add]
        congr 1
        omega
      rw [location, parts, ← BitVec.add_assoc]
      change c.cpu.regs.get .rsp - 48#64 + 48#64 + _ = _
      rw [BitVec.sub_add_cancel]
    rw [atLink]
    exact c.linkRead _ (caller_region_contains_offset _ c.returnValid (i - 48) (by change i - 48 < 8; omega))

private theorem pop_state (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none) :
    execute (slots.map popInstruction) s = slots.foldl restoreSlot s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot more ih =>
    change execute (more.map popInstruction) (step (popInstruction slot) s) = _
    rw [pop_step _ _ live]
    exact ih _ live

set_option maxRecDepth 8192 in
private theorem released_state (s : Cpu) (live : s.ms = none) :
    execute releaseCode s = readyReturn s 520#64 7 := by
  change execute (returnSlots.map popInstruction)
    (step ⟨.bin .add .q (.reg .rsp) (.imm 520#64), 7⟩ s) = _
  rw [release_step _ _ _ live]
  exact pop_state (releaseFrame s 520#64 7) returnSlots live

private theorem pop_frame (s : Cpu) (slots : List (GPR × Nat)) :
    (slots.foldl restoreSlot s).mem = s.mem ∧ (slots.foldl restoreSlot s).ms = s.ms := by
  induction slots generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons one more ih => exact ih (restoreSlot s one)

set_option maxRecDepth 8192 in
private theorem return_frame_before (s : Cpu) (live : s.ms = none) :
    (execute releaseCode s).mem = s.mem ∧ (execute releaseCode s).ms = none := by
  rw [released_state s live]
  obtain ⟨same, awake⟩ := pop_frame (releaseFrame s 520#64 7) returnSlots
  exact ⟨same, awake.trans live⟩

def epilogueEvents (s : Cpu) : List Event := straightEvents restoreFrame s

set_option maxRecDepth 8192 in
theorem native_epilogue {base : Val} (call : Invocation base) {s : Cpu}
    (position : s.rip = base + 1084#64) (live : s.ms = none)
    (code : loaded instructions base s) (stack : s.regs.get .rsp = call.cpu.regs.get .rsp - 568#64) :
    NativeReplay base (scopeOf base call.cpu) call.authority s (epilogueEvents s) (restored s) := by
  have grants := return_grants call s live stack
  rw [restore_split, data_grants_append] at grants
  let before := execute releaseCode s
  have alive := (return_frame_before s live).2
  have effect : before.mem = s.mem := (return_frame_before s live).1
  have codeAt : loaded instructions base before := by
    simpa only [Crypto.Poly1305.X86_64.loaded, effect] using code
  have decode : checkSetup 1084 releaseCode = true := by decide +kernel
  have retOp : decodeAt 1101 = some returnInstr := by decide +kernel
  have shape : releaseCode.all (fun i => operationChecked i.op && linear i) = true := by decide +kernel
  have first := run_linear (offset := 1084) position (by decide +kernel) decode code call.images.topRights
    call.imageScope.main (fun _ h => have allowed := Bool.and_eq_true_iff.mp (List.all_eq_true.mp shape _ h)
      .standard (operation_checked allowed.1) allowed.2) (lower_grants grants.1) alive
  have retPC : before.rip = base + BitVec.ofNat 64 1101 := by
    change (execute releaseCode s).rip = _
    rw [Crypto.X25519.Mul.X86_64.linear_address s releaseCode shape alive, position, BitVec.add_assoc]
    rfl
  obtain ⟨⟨data, seen, allowed⟩, _⟩ := grants.2
  have finish := main_step retPC (by decide) retOp codeAt call.imageScope.main call.images.topRights alive
    (observed_site seen) (local_effect (operation_checked rfl) alive seen) allowed
  unfold epilogueEvents restored
  rw [restore_split, straightEvents_append, execute_append]
  simp only [straightEvents, observed_site seen, Option.getD_some]
  exact first.append finish

end Crypto.X25519.Ladder.X86_64
