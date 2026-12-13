import Proofs.ChaCha20.X86ReplayPath
import Proofs.ChaCha20.X86XorTrace

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64
  (frameEnterEvents frameReturnEvents saveEvents restoreEvents saveSlots returnSlots allocate)

def permittedData (authority : Authority) (events : List Event) : Prop :=
  ∀ e ∈ events, ∀ a ∈ e.2.2, ∀ p, DataByte a p → canonical p = true ∧
    if a.write then authority.writable p else authority.readable p

abbrev RegionGrants (authority : Authority) (write : Bool) (p : Val) (n : Nat) :=
  ∀ i < n, canonical (atByte p i) = true ∧
    if write then authority.writable (atByte p i) else authority.readable (atByte p i)

private theorem RegionGrants.access {authority : Authority} {write : Bool} {p : Val} {n : Nat}
    (region : RegionGrants authority write p n) {a : Val} (covered : DataByte ⟨write, p, n⟩ a) :
    canonical a = true ∧ if write then authority.writable a else authority.readable a := by
  obtain ⟨j, hj, rfl⟩ := covered
  exact region j hj

private theorem RegionGrants.slice {authority : Authority} {write : Bool} {p : Val} {n : Nat}
    (region : RegionGrants authority write p n) (offset count : Nat) (fits : offset + count ≤ n) :
    RegionGrants authority write (atByte p offset) count := by
  intro j hj
  simpa only [atByte_add] using region (offset + j) (by omega)

theorem data_append {authority : Authority} {a b : List Event} :
    permittedData authority (a ++ b) ↔ permittedData authority a ∧ permittedData authority b := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨ha, hb⟩ e h
    rcases List.mem_append.mp h with h | h
    · exact ha e h
    · exact hb e h

private theorem blank_data (authority : Authority) (code : List Instr) (pc : Val) :
    permittedData authority (blankEvents code pc) := by
  induction code generalizing pc with
  | nil => simp [blankEvents, permittedData]
  | cons i tail ih =>
    intro e he a ha p hp
    rcases List.mem_cons.mp he with rfl | seen
    · exact (List.not_mem_nil ha).elim
    · exact ih _ e seen a ha p hp

private theorem no_control_data (authority : Authority) (w : CopyWidth) (pc : Val) :
    permittedData authority (controlEvents w pc) := by
  cases w <;> simp [controlEvents, CopyWidth.control, permittedData]

private theorem single_data {authority : Authority} {write : Bool} {address pc : Val} {n : Nat} {i : Instr}
    (grants : RegionGrants authority write address n) :
    permittedData authority [(pc, i, [⟨write, address, n⟩])] := by
  intro e he a ha p hp
  cases List.mem_singleton.mp he
  cases List.mem_singleton.mp ha
  exact grants.access hp

attribute [local irreducible] execute runCopy in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5700000 in
theorem copy_data {authority : Authority} (w : CopyWidth) (n : Nat) (s : Cpu)
    (entry : CopyEntry w n s)
    (input : RegionGrants authority false (source s) (w.bytes * n))
    (output : RegionGrants authority true (target s) (w.bytes * n))
    (pad : RegionGrants authority false (scratch s) (w.bytes * n)) :
    permittedData authority (observations (copyPath w n) s) := by
  induction n generalizing s with
  | zero => simp [copyPath, observations, permittedData]
  | succ n ih =>
    rw [copyPath, observations_append]
    have copied := copy_step w s entry.live
    have room : w.bytes ≤ w.bytes * (n + 1) := by rw [Nat.mul_succ]; omega
    have first : permittedData authority (observations w.cycle s) := by
      rw [CopyWidth.cycle, observations_append, copy_events w s entry.live, control_events _ _ copied.2.2.1]
      apply data_append.mpr
      refine ⟨?_, no_control_data _ _ _⟩
      rw [copyEvents, show ∀ (x : Event) y z, [x, y, z] = [x] ++ [y] ++ [z] from fun _ _ _ => rfl]
      refine data_append.mpr ⟨data_append.mpr ⟨single_data ?_, single_data ?_⟩, single_data ?_⟩
      · exact fun j hj => input j (hj.trans_le room)
      · exact fun j hj => pad j (hj.trans_le room)
      · exact fun j hj => output j (hj.trans_le room)
    apply data_append.mpr
    refine ⟨first, ?_⟩
    cases n with
    | zero => simp [copyPath, observations, permittedData]
    | succ n =>
      have advance := copy_advance w (n + 1) s entry
      have step : execute w.cycle s = copyNext w s := by
        simp only [CopyWidth.cycle, copyNext, execute, List.foldl_append]
      rw [step]
      apply ih _ (advance.entry (Nat.succ_ne_zero _))
      · rw [advance.source]
        exact input.slice _ _ (by rw [Nat.mul_succ w.bytes (n + 1)]; omega)
      · rw [advance.target]
        exact output.slice _ _ (by rw [Nat.mul_succ w.bytes (n + 1)]; omega)
      · rw [advance.scratch]
        exact pad.slice _ _ (by rw [Nat.mul_succ w.bytes (n + 1)]; omega)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private theorem block_checked :
    blockPath.all (fun i => blockForm i.op) = true ∧
    ((blockPath.take (blockPath.length - 1)).all (fun i => !Crypto.X86_64.isReturn i)) = true := by
  decide +kernel

private theorem no_return_before_tail (i j : Instr) (tail : List Instr)
    (h : ((i :: j :: tail).take ((i :: j :: tail).length - 1)).all
      (fun i => !Crypto.X86_64.isReturn i) = true) :
    Crypto.X86_64.isReturn i = false ∧
      ((j :: tail).take ((j :: tail).length - 1)).all (fun i => !Crypto.X86_64.isReturn i) = true := by
  have index : (i :: j :: tail).length - 1 = ((j :: tail).length - 1) + 1 := by
    simp only [List.length_cons]
    omega
  rw [index] at h
  simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true] at h
  exact ⟨by cases step : Crypto.X86_64.isReturn i <;> simp_all, h.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
private theorem AddressPath.block_data {base : Val} {s t : Cpu} {code : List Instr} {authority : Authority}
    (path : AddressPath base s code t) (grants : BlockAuthority base s authority) (complete : t.ms = none)
    (forms : code.all (fun i => blockForm i.op) = true)
    (returnLast : (code.take (code.length - 1)).all (fun i => !Crypto.X86_64.isReturn i) = true) :
    permittedData authority (observations code s) := by
  induction path with
  | nil => simp [permittedData, observations]
  | @step s t off i tail pc fits decoded later ih =>
    obtain ⟨accesses, observe, allowed⟩ := permitted_block_step pc decoded authority grants
    intro e member
    simp only [observations, observe, Option.getD_some, List.mem_cons] at member
    rcases member with rfl | there
    · exact allowed.2
    · cases tail with
      | nil => exact (List.not_mem_nil there).elim
      | cons j tail =>
        have ret := no_return_before_tail i j tail returnLast
        have completed : (execute (j :: tail) (X86.step i s)).ms = none := by
          have pathRun {s t : Cpu} {code : List Instr} (p : AddressPath base s code t) :
              execute code s = t := p.linked.executes
          rw [pathRun later]; exact complete
        have live := Crypto.Keccak256.X86_64.step_live_before i s
          (Crypto.Keccak256.X86_64.run_live_before _ _ completed)
        have allowedForms := Bool.and_eq_true_iff.mp forms
        have kept (r : GPR) (other : r ≠ .rax) := address_registers i s allowedForms.1 ret.1 live r other
        have next : BlockAuthority base (X86.step i s) authority := by
          refine ⟨grants.code, ?_, ?_, ?_, ?_, grants.literal, ?_⟩
          · simpa only [keyAddress, kept .rdi (by decide)] using grants.key
          · simpa only [counterAddress, kept .rsi (by decide)] using grants.counter
          · simpa only [nonceAddress, kept .rdx (by decide)] using grants.nonce
          · simpa only [outputAddress, kept .rcx (by decide)] using grants.output
          · simpa only [kept .rsp (by decide)] using grants.link
        exact ih next complete allowedForms.2 ret.2 e there

theorem block_data {base : Val} {s : Cpu} {authority : Authority} (entry : BlockEntry s)
    (pc : s.rip = base) (grants : BlockAuthority base s authority) :
    permittedData authority (observations blockPath s) :=
  (block_path s pc entry).block_data grants
    (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (block_serial s entry).live))
    block_checked.1 block_checked.2


structure StreamAuthority (base : Val) (s : Cpu) (authority : Authority) : Prop where
  code : ∀ j < blockSize, canonical (atByte base j) = true ∧ authority.executable (atByte base j)
  literal : RegionGrants authority false (base + 0x480#64) 16
  key : RegionGrants authority false (streamKey s) 32
  nonce : RegionGrants authority false (streamNonce s) 12
  source : RegionGrants authority false (sourceBase s) (streamLength s)
  target : RegionGrants authority true (targetBase s) (streamLength s)
  padWrite : RegionGrants authority true (s.regs.get .rsp) 64
  padRead : RegionGrants authority false (s.regs.get .rsp) 64
  counterWrite : RegionGrants authority true (counterStack s) 4
  counterRead : RegionGrants authority false (counterStack s) 4
  linkWrite : RegionGrants authority true (callStack s) 8
  linkRead : RegionGrants authority false (callStack s) 8

private theorem StreamAuthority.after_guard {base : Val} {s : Cpu} {authority : Authority}
    (grants : StreamAuthority base s authority) (entry : StreamEntry s) :
    StreamAuthority base (execute inputGuard s) authority := by
  have regs := (guard_effect s entry.live entry.code.exit).2.2.1
  refine ⟨grants.code, grants.literal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [streamKey, streamNonce, sourceBase, targetBase, streamLength, callStack, counterStack, regs]
  all_goals first | exact grants.key | exact grants.nonce | exact grants.source | exact grants.target |
    exact grants.padWrite | exact grants.padRead | exact grants.counterWrite | exact grants.counterRead |
    exact grants.linkWrite | exact grants.linkRead

private theorem StreamAuthority.after_advance {base : Val} {s : Cpu} {authority : Authority}
    (grants : StreamAuthority base s authority) (full : 64 ≤ streamLength s)
    (step : FullChunk s (advancedChunk s)) : StreamAuthority base (advancedChunk s) authority := by
  refine ⟨grants.code, grants.literal, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [step.key]; exact grants.key
  · rw [step.nonce]; exact grants.nonce
  · rw [step.src, step.count]; exact grants.source.slice _ _ (by omega)
  · rw [step.dst, step.count]; exact grants.target.slice _ _ (by omega)
  · rw [step.stack]; exact grants.padWrite
  · rw [step.stack]; exact grants.padRead
  · rw [counterStack, step.stack]; exact grants.counterWrite
  · rw [counterStack, step.stack]; exact grants.counterRead
  · rw [callStack, step.stack]; exact grants.linkWrite
  · rw [callStack, step.stack]; exact grants.linkRead

private theorem live_ms {s : Cpu} (h : s.stopped = false) : s.ms = none :=
  Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h)

attribute [local irreducible] execute runCopy runBlock startChunk enterBlock nestedBlock runSlice runChunks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5400000 in
theorem iteration_data {base : Val} {authority : Authority} (s : Cpu) (entry : IterationEntry s)
    (pc : s.rip = atByte base (xorBodyOffset + 0x25)) (grants : StreamAuthority base s authority) :
    permittedData authority (observations (iterationPath s) s) := by
  have args := call_effect s entry.block.live entry.block.target
  have blockPC : (enterBlock s).rip = base := by
    rw [args]
    change s.rip - 432#64 = base
    rw [pc]
    simp [atByte, xorBodyOffset, xorOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have callee : BlockAuthority base (enterBlock s) authority := by
    rw [args]
    refine ⟨grants.code, ?_, ?_, ?_, ?_, grants.literal, ?_⟩
    · simpa (config := {decide := true}) only [keyAddress, blockEntry, callRegisters, Regs.get_set_ne,
        Regs.get_set_same] using grants.key
    · simpa (config := {decide := true}) only [counterAddress, blockEntry, callRegisters, Regs.get_set_ne,
        Regs.get_set_same] using grants.counterRead
    · simpa (config := {decide := true}) only [nonceAddress, blockEntry, callRegisters, Regs.get_set_ne,
        Regs.get_set_same] using grants.nonce
    · simpa (config := {decide := true}) only [outputAddress, blockEntry, callRegisters, Regs.get_set_ne,
        Regs.get_set_same] using grants.padWrite
    · simpa only [blockEntry, Regs.get_set_same] using grants.linkRead
  have block := block_data (nested_admitted s entry.block).1 blockPC callee
  have nested := nested_effect s entry.block
  have choose := select_effect (nestedBlock s) nested.live (by
    rw [nested.returns]; simpa only [callReturn, BitVec.add_assoc] using entry.tail)
  have p := prepare_copy s entry
  rw [iteration_observations s entry]
  simp only [data_append]
  refine ⟨⟨⟨⟨?_, block⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [call_events s (live_ms entry.block.live)]
    exact data_append.mpr ⟨data_append.mpr ⟨data_append.mpr ⟨blank_data _ _ _,
      single_data grants.counterWrite⟩, blank_data _ _ _⟩, single_data grants.linkWrite⟩
  · rw [observations_blank _ _ (by decide +kernel) (live_ms choose.live)]
    exact blank_data _ _ _
  · rw [observations_blank _ _ (by decide +kernel) (by rw [index_exec]; exact live_ms p.live)]
    exact blank_data _ _ _
  · obtain ⟨src, dst, pad⟩ := p.addresses
    have rights (w : CopyWidth) (n : Nat) (copy : CopyEntry w n (startChunk s))
        (count : w.bytes * n = chunkLength s) :
        permittedData authority (observations (copyPath w n) (startChunk s)) := by
      have toInput := (Nat.min_le_right 64 (streamLength s))
      have toPad := (Nat.min_le_left 64 (streamLength s))
      apply copy_data _ _ _ copy
      · rw [src, count]; exact fun j hj => grants.source j (hj.trans_le toInput)
      · rw [dst, count]; exact fun j hj => grants.target j (hj.trans_le toInput)
      · rw [pad, count]; exact fun j hj => grants.padRead j (hj.trans_le toPad)
    unfold copyInstructions
    split
    next short =>
      have width := Nat.min_eq_right (Nat.le_of_lt short)
      exact rights .byte _ (p.tail_entry entry short) (by simp [CopyWidth.bytes, chunkLength, width])
    next full =>
      have width := Nat.min_eq_left (Nat.le_of_not_lt full)
      exact rights .word _ (p.word_entry entry (Nat.le_of_not_lt full)) (by simp [CopyWidth.bytes, chunkLength, width])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem chunks_data {base : Val} {authority : Authority} (n : Nat) (s : Cpu) (entry : StreamEntry s)
    (grants : StreamAuthority base s authority) (count : n = (streamLength s + 63) / 64)
    (pc : s.rip = atByte base (xorBodyOffset + 0x20)) : permittedData authority (observations (chunksPath n s) s) := by
  have guard (s : Cpu) (e : StreamEntry s) : permittedData authority (observations inputGuard s) := by
    rw [observations_blank _ _ (by decide +kernel) (live_ms (guard_effect s e.live e.code.exit).2.2.2)]
    exact blank_data _ _ _
  induction n generalizing s with
  | zero => rw [chunksPath]; exact guard s entry
  | succ n ih =>
    have positive : 0 < streamLength s := by omega
    have readyEntry := iteration_from_guard entry positive
    have middle := iteration_data (execute inputGuard s) readyEntry (body_at_guard entry positive pc)
      (grants.after_guard entry)
    by_cases small : streamLength s < 64
    · rw [chunk_events_tail n s small]
      exact data_append.mpr ⟨guard s entry, middle⟩
    · have full : 64 ≤ streamLength s := Nat.le_of_not_lt small
      have moved := advance_chunk s entry full
      have copy := copy_chunk s entry positive
      rw [chunk_events_full n s entry full pc]
      simp only [data_append]
      exact ⟨⟨⟨guard s entry, middle⟩, blank_data _ _ _⟩, ih (advancedChunk s) (moved.entry copy entry)
        (grants.after_advance full moved) (by rw [moved.count]; omega) (moved.pc.trans pc)⟩

private theorem save_data {authority : Authority} (slots : List (GPR × Nat)) (pc sp : Val)
    (stack : ∀ j < slots.length, RegionGrants authority true (sp - BitVec.ofNat 64 (8 * (j + 1))) 8) :
    permittedData authority (saveEvents pc sp slots) := by
  induction slots generalizing pc sp with
  | nil => simp [saveEvents, permittedData]
  | cons item rest ih =>
    obtain ⟨r, width⟩ := item
    change permittedData authority
      ([(pc, ⟨.push .q (.reg r), width⟩, [⟨true, sp - 8#64, 8⟩])] ++
        saveEvents (pc + BitVec.ofNat 64 width) (sp - 8#64) rest)
    apply data_append.mpr
    refine ⟨single_data (stack 0 (by simp)), ih _ _ ?_⟩
    intro j hj
    have addr : (sp - 8#64) - BitVec.ofNat 64 (8 * (j + 1)) = sp - BitVec.ofNat 64 (8 * (j + 1 + 1)) := by
      rw [BitVec.sub_sub]
      change _ = sp - BitVec.ofNat 64 (8 * (j + 1) + 8)
      rw [BitVec.ofNat_add, BitVec.add_comm 8#64]
    rw [addr]
    exact stack (j + 1) (by simpa)

private theorem restore_data {authority : Authority} (slots : List (GPR × Nat)) (pc sp : Val)
    (stack : ∀ j ≤ slots.length, RegionGrants authority false (atByte sp (8 * j)) 8) :
    permittedData authority (restoreEvents pc sp slots) := by
  induction slots generalizing pc sp with
  | nil =>
    rw [restoreEvents]
    have first := stack 0 (by decide)
    change RegionGrants authority false (sp + 0#64) 8 at first
    rw [BitVec.add_zero] at first
    exact single_data first
  | cons item rest ih =>
    change permittedData authority
      ([(pc, Crypto.HMACSHA256.X86_64.popInstruction item, [⟨false, sp, 8⟩])] ++
        restoreEvents (pc + BitVec.ofNat 64 item.2) (sp + 8#64) rest)
    have first := stack 0 (by simp)
    change RegionGrants authority false (sp + 0#64) 8 at first
    rw [BitVec.add_zero] at first
    refine data_append.mpr ⟨single_data first, ih _ _ ?_⟩
    intro j hj
    have pos : atByte (sp + 8#64) (8 * j) = atByte sp (8 * (j + 1)) := by
      rw [show sp + 8#64 = atByte sp 8 from rfl, atByte_add, Nat.mul_succ, Nat.add_comm 8]
    rw [pos]
    exact stack (j + 1) (by simpa)

theorem entry_data {authority : Authority} (s : Cpu) (live : s.ms = none)
    (stack : RegionGrants authority true (s.regs.get .rsp - 128#64) 128) :
    permittedData authority (observations xorEnter s) := by
  rw [enter_events s live, data_append]
  refine ⟨?_, blank_data _ _ _⟩
  unfold frameEnterEvents
  apply data_append.mpr
  refine ⟨save_data _ _ _ ?_, by simp [permittedData]⟩
  intro j hj
  have count : j < 6 := hj
  have addr : s.regs.get .rsp - BitVec.ofNat 64 (8 * (j + 1)) =
      atByte (s.regs.get .rsp - 128#64) (128 - 8 * (j + 1)) := by
    have sums : (128 - 8 * (j + 1)) + 8 * (j + 1) = 128 := by omega
    have expand := congrArg (BitVec.ofNat 64) sums
    rw [BitVec.ofNat_add] at expand
    have lookup : BitVec.ofNat 64 (128 - 8 * (j + 1)) = 128#64 - BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [← expand, BitVec.add_sub_cancel]
    rw [atByte, lookup]
    let delta := BitVec.ofNat 64 (8 * (j + 1))
    let top := s.regs.get .rsp
    change top - delta = top - 128#64 + (128#64 - delta)
    calc
      top - delta = (top - 128#64 + 128#64) - delta := by rw [BitVec.sub_add_cancel]
      _ = _ := by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [addr]
  exact stack.slice _ _ (by omega)

theorem exit_data {authority : Authority} (s : Cpu) (live : s.ms = none) (sp : Val)
    (frame : s.regs.get .rsp = sp - 120#64)
    (stack : RegionGrants authority false (sp - 128#64) 128)
    (link : RegionGrants authority false sp 8) : permittedData authority (observations xorReturn s) := by
  rw [return_events s live]
  intro e member
  rcases List.mem_append.mp member with prelude | member
  · simp [blankEvents, xorSuccess] at prelude
    subst e
    simp
  unfold frameReturnEvents at member
  rcases List.mem_cons.mp member with rfl | rest
  · simp
  refine restore_data _ _ _ ?_ e rest
  have localSize : Crypto.HMACSHA256.X86_64.HmacRoutine.entry.locals = 72#64 := rfl
  intro j hj
  have count : j ≤ 6 := hj
  rw [frame, localSize]
  have pos : atByte (sp - 120#64 + 72#64) (8 * j) = atByte (sp - 128#64) (80 + 8 * j) := by
    have sameFrame : sp - 120#64 + 72#64 = sp - 128#64 + 80#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [atByte, atByte, BitVec.ofNat_add, ← BitVec.add_assoc, sameFrame]
  rw [pos]
  by_cases last : j = 6
  · subst j
    change RegionGrants authority false (sp - 128#64 + 128#64) 8
    rwa [BitVec.sub_add_cancel]
  · exact stack.slice _ _ (by omega)

end Crypto.ChaCha20.X86_64
