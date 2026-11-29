import Proofs.HKDFSHA256.X86ExpandFrame
import Proofs.HMACSHA256.X86Guard
import Proofs.HMACSHA256.X86EntryTrace

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64
open Crypto.Baseline (Authority)
open scoped Crypto.HMACSHA256.X86_64
open Crypto.HMACSHA256.X86_64 (decodeRange routineAddress branch_step move_reg q_trunc
  LinkedExecution RangeReady rangeStates rangeAddresses staticEvents rangeEvents ReadWord word_rights localAccesses
  localBodies range_ready_of_events linked_ready_range_executes)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def lengthCode : List Instr := [
  ⟨.mov .q (.reg .r14) (.mem {base := some .rdx}), 3⟩,
  ⟨.mov .d (.reg .rax) (.imm 2), 5⟩,
  ⟨.bin .cmp .q (.reg .r14) (.imm 8160), 7⟩,
  ⟨.jcc .a 429, 6⟩]

def scratchCode : List Instr := [
  ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
  ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
  ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩,
  ⟨.mov .q (.reg .r13) (.reg .r8), 3⟩,
  ⟨.mov .q (.reg .rbx) (.mem {base := some .rbp, disp := 16}), 4⟩,
  ⟨.mov .q (.reg .rcx) (.mem {base := some .r12}), 4⟩,
  ⟨.bin .sub .q (.reg .rcx) (.imm 129), 7⟩,
  ⟨.jcc .b 394, 6⟩]

def scratchCheck : List Instr := [
  ⟨.bin .cmp .q (.reg .rcx) (.reg .rbx), 3⟩, ⟨.jcc .b 385, 6⟩]

def outputCode : List Instr := [
  ⟨.mov .q (.reg .rcx) (.mem {base := some .r13}), 4⟩,
  ⟨.bin .sub .q (.reg .rcx) (.imm 24), 4⟩,
  ⟨.jcc .b 371, 6⟩]

def outputCheck : List Instr := [
  ⟨.bin .cmp .q (.reg .rcx) (.reg .r14), 3⟩, ⟨.jcc .b 362, 6⟩]

theorem decodedLength : decodeRange expand 0xe 4 = some lengthCode := by decide +kernel
theorem decodedScratch : decodeRange expand 0x23 8 = some scratchCode := by decide +kernel
theorem decodedScratchCheck : decodeRange expand 0x46 2 = some scratchCheck := by decide +kernel
theorem decodedOutput : decodeRange expand 0x4f 3 = some outputCode := by decide +kernel
theorem decodedOutputCheck : decodeRange expand 0x5d 2 = some outputCheck := by decide +kernel

private theorem load (s : Cpu) (dst src : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg dst) (.mem {base := some src, disp := off}), len⟩ s =
      { s with
        regs := s.regs.set dst (s.mem.readSize .q (s.regs.get src + off))
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip, Value.writeView, Ea.addr, Ea.offset, q_trunc]

private theorem mov_status (s : Cpu) (v : Val) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm v), 5⟩ s =
      { s with regs := s.regs.set .rax (Value.trunc .d v), rip := s.rip + 5#64 } := by
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Value.writeView]

private theorem compare_imm (s : Cpu) (r : GPR) (v : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg r) (.imm v), len⟩ s =
      { s with flags := Flags.sub .q (s.regs.get r) v s.flags, rip := s.rip + BitVec.ofNat 64 len } := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, q_trunc]

private theorem compare_reg (s : Cpu) (a b : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg a) (.reg b), len⟩ s =
      { s with flags := Flags.sub .q (s.regs.get a) (s.regs.get b) s.flags, rip := s.rip + BitVec.ofNat 64 len } := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, q_trunc]

private theorem subtract (s : Cpu) (v : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rcx) (.imm v), len⟩ s =
      { s with
        regs := s.regs.set .rcx (s.regs.get .rcx - v)
        flags := Flags.sub .q (s.regs.get .rcx) v s.flags
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.subResult, Value.writeView, q_trunc]

private theorem above (a b : Val) (flags : Flags) :
    (!(Flags.sub .q a b flags).cf && !(Flags.sub .q a b flags).zf) = decide (b.toNat < a.toNat) := by
  have zero : (a - b == 0#64) = decide (a.toNat = b.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have sum := BitVec.sub_add_cancel a b
      rw [h, BitVec.zero_add] at sum
      exact congrArg BitVec.toNat sum.symm
    · intro h
      rw [BitVec.eq_of_toNat_eq h, BitVec.sub_self]
  simp only [Flags.sub, Flags.fromResult, Flags.subCF, Flags.subResult, Value.uval, Value.isZero, q_trunc]
  change (!decide (a.toNat < b.toNat) && !(a - b == 0#64)) = _
  rw [zero]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem branch_above (s : Cpu) (disp : Val) (live : s.ms = none)
    (target : canonical (s.rip + 6#64 + disp) = true) :
    step ⟨.jcc .a disp, 6⟩ s = { s with
      rip := if !s.flags.cf && !s.flags.zf then s.rip + 6#64 + disp else s.rip + 6#64} := by
  simp [step, Cpu.stopped, live, Cc.eval, Cpu.setRipChecked, Cpu.setRip, target]
  split <;> rfl

def lengthState (s : Cpu) : Cpu :=
  let len := s.mem.readSize .q (s.regs.get .rdx)
  { s with
    regs := (s.regs.set .r14 len).set .rax 2
    flags := Flags.sub .q len 8160 s.flags
    rip := s.rip + (if 8160 < len.toNat then 450 else 21) }

def scratchState (s : Cpu) : Cpu :=
  let cap := s.mem.readSize .q (s.regs.get .rcx)
  let count := s.mem.readSize .q (s.regs.get .rsi + 16)
  let regs := ((((s.regs.set .rax 1).set .rbp (s.regs.get .rsi)).set .r12
    (s.regs.get .rcx)).set .r13 (s.regs.get .r8)).set .rbx count
  { s with
    regs := regs.set .rcx (cap - 129)
    flags := Flags.sub .q cap 129 s.flags
    rip := s.rip + (if cap.toNat < 129 then 429 else 35) }

def outputState (s : Cpu) : Cpu :=
  let cap := s.mem.readSize .q (s.regs.get .r13)
  { s with
    regs := s.regs.set .rcx (cap - 24)
    flags := Flags.sub .q cap 24 s.flags
    rip := s.rip + (if cap.toNat < 24 then 385 else 14) }

def countState (s : Cpu) (r : GPR) (failure : Val) : Cpu :=
  { s with
    flags := Flags.sub .q (s.regs.get .rcx) (s.regs.get r) s.flags
    rip := s.rip + (if (s.regs.get .rcx).toNat < (s.regs.get r).toNat then failure else 9) }

theorem length_model (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 450#64) = true) :
    X86.run lengthCode s = lengthState s := by
  simp only [lengthCode, X86.run, List.foldl_cons, List.foldl_nil]
  rw [load _ _ _ _ _ live, mov_status, compare_imm, branch_above]
  all_goals try exact live
  · simp (config := {decide := true}) [lengthState, Regs.get_set_same, Regs.get_set_ne, above, show Value.trunc .d 2#64 = 2#64 from by decide,
      BitVec.add_assoc, decide_eq_true_eq] <;> split <;> rfl
  · simpa only [BitVec.add_assoc] using target

theorem scratch_model (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 429#64) = true) :
    X86.run scratchCode s = scratchState s := by
  simp only [scratchCode, X86.run, List.foldl_cons, List.foldl_nil]
  rw [mov_status _ _ live, move_reg _ .rbp .rsi, move_reg _ .r12 .rcx, move_reg _ .r13 .r8,
    load _ .rbx .rbp 16 4, load _ .rcx .r12 0 4, subtract, branch_step]
  all_goals try exact live
  · simp (config := {decide := true}) [scratchState, Regs.get_set_same, Regs.get_set_ne, show Value.trunc .d 1#64 = 1#64 from by decide, Flags.sub,
      Flags.fromResult, Flags.subCF, Value.uval, q_trunc, BitVec.add_assoc] <;> split <;> rfl
  · simpa only [BitVec.add_assoc] using target

theorem output_model (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 385#64) = true) :
    X86.run outputCode s = outputState s := by
  simp only [outputCode, X86.run, List.foldl_cons, List.foldl_nil]
  rw [load _ _ _ _ _ live, subtract, branch_step]
  all_goals try exact live
  · simp (config := {decide := true}) [outputState, Regs.get_set_same, Flags.sub,
      Flags.fromResult, Flags.subCF, Value.uval, q_trunc, BitVec.add_assoc] <;> split <;> rfl
  · simpa only [BitVec.add_assoc] using target

private theorem count_model (s : Cpu) (r : GPR) (branch : Val)
    (live : s.ms = none) (target : canonical (s.rip + (9#64 + branch)) = true) :
    X86.run [⟨.bin .cmp .q (.reg .rcx) (.reg r), 3⟩, ⟨.jcc .b branch, 6⟩] s =
      countState s r (9#64 + branch) := by
  simp only [X86.run, List.foldl_cons, List.foldl_nil]
  rw [compare_reg _ _ _ _ live, branch_step]
  all_goals try exact live
  · simp [countState, Flags.sub, Flags.fromResult, Flags.subCF, Value.uval, q_trunc, BitVec.add_assoc]
    split <;> rfl
  · change canonical (s.rip + 3#64 + 6#64 + branch) = true
    rw [BitVec.add_assoc s.rip 3#64 6#64, BitVec.add_assoc]
    exact target

theorem scratch_count_model (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 394#64) = true) :
    X86.run scratchCheck s = countState s .rbx 394 :=
  count_model s .rbx 385 live target

theorem output_count_model (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 371#64) = true) :
    X86.run outputCheck s = countState s .r14 371 :=
  count_model s .r14 362 live target



private theorem length_ready {base : Val} {authority : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0xe#64) (live : s.ms = none)
    (direction : s.flags.df = false) (code : ExpandTextRights base authority)
    (rd : ReadWord authority (s.regs.get .rdx)) :
    RangeReady expand base authority 0xe s lengthCode := by
  refine range_ready_of_events decodedLength (by decide +kernel) (by decide +kernel) ?_
    (fun i hi => ⟨(code i hi).1, (code i hi).2.1⟩) ?_ ?_ ?_
  · unfold lengthCode
    hmac_x86_known
  · simp only [lengthCode, rangeStates, rangeAddresses, List.map_cons, List.map_nil, load, mov_status,
      compare_imm, live, pc, BitVec.add_assoc]
  · simp [lengthCode, rangeStates, load, mov_status, compare_imm, live, direction, Flags.sub, Flags.fromResult]
  · intro e occurred a observed p hit
    have events := And.intro occurred observed
    simp (config := {decide := true}) only [lengthCode, rangeEvents, load, mov_status, compare_imm, live,
      localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes,
      show (0 : Val) = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero,
      List.nil_append, List.append_nil, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at events
    rcases events with ⟨h | h | h | h, report⟩ <;> rw [h] at report
    all_goals try exact False.elim (List.not_mem_nil report)
    obtain rfl : a = ⟨false, s.regs.get .rdx, 8⟩ := List.mem_singleton.mp report
    exact word_rights authority false _ rd p hit

private theorem scratch_ready {base : Val} {authority : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0x23#64) (live : s.ms = none)
    (direction : s.flags.df = false) (code : ExpandTextRights base authority)
    (scratch : ReadWord authority (s.regs.get .rcx))
    (info : ReadWord authority (s.regs.get .rsi + 16#64)) :
    RangeReady expand base authority 0x23 s scratchCode := by
  refine range_ready_of_events decodedScratch (by decide +kernel) (by decide +kernel) ?_
    (fun i hi => ⟨(code i hi).1, (code i hi).2.1⟩) ?_ ?_ ?_
  · unfold scratchCode
    hmac_x86_known
  · simp only [scratchCode, rangeStates, rangeAddresses, List.map_cons, List.map_nil, load, mov_status,
      move_reg, subtract, live, pc, BitVec.add_assoc]
  · simp [scratchCode, rangeStates, load, mov_status, move_reg, subtract, live, direction, Flags.sub, Flags.fromResult]
  · intro e occurred a observed p hit
    have events := And.intro occurred observed
    simp (config := {decide := true}) only [scratchCode, rangeEvents, load, mov_status, move_reg, subtract, live,
      localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes,
      show (0 : Val) = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero, Regs.get_set_same, Regs.get_set_ne,
      List.nil_append, List.append_nil, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at events
    rcases events with ⟨h | h | h | h | h | h | h | h, report⟩ <;> rw [h] at report
    all_goals try exact False.elim (List.not_mem_nil report)
    · obtain rfl : a = ⟨false, s.regs.get .rsi + 16#64, 8⟩ := List.mem_singleton.mp report
      exact word_rights authority false _ info p hit
    · obtain rfl : a = ⟨false, s.regs.get .rcx, 8⟩ := List.mem_singleton.mp report
      exact word_rights authority false _ scratch p hit

private theorem output_ready {base : Val} {authority : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0x4f#64) (live : s.ms = none)
    (direction : s.flags.df = false) (code : ExpandTextRights base authority)
    (rd : ReadWord authority (s.regs.get .r13)) :
    RangeReady expand base authority 0x4f s outputCode := by
  refine range_ready_of_events decodedOutput (by decide +kernel) (by decide +kernel) ?_
    (fun i hi => ⟨(code i hi).1, (code i hi).2.1⟩) ?_ ?_ ?_
  · unfold outputCode
    hmac_x86_known
  · simp only [outputCode, rangeStates, rangeAddresses, List.map_cons, List.map_nil, load,
      subtract, live, pc, BitVec.add_assoc]
  · simp [outputCode, rangeStates, load, subtract, live, direction, Flags.sub, Flags.fromResult]
  · intro e occurred a observed p hit
    have events := And.intro occurred observed
    simp (config := {decide := true}) only [outputCode, rangeEvents, load, subtract, live,
      localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes,
      show (0 : Val) = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero,
      List.nil_append, List.append_nil, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at events
    rcases events with ⟨h | h | h, report⟩ <;> rw [h] at report
    all_goals try exact False.elim (List.not_mem_nil report)
    obtain rfl : a = ⟨false, s.regs.get .r13, 8⟩ := List.mem_singleton.mp report
    exact word_rights authority false _ rd p hit

private theorem count_ready {base : Val} {authority : Authority} {off : Nat} (s : Cpu) (reg : GPR) (disp : Val)
    (pc : s.rip = routineAddress base expand + BitVec.ofNat 64 off) (live : s.ms = none)
    (direction : s.flags.df = false) (code : ExpandTextRights base authority)
    (decoded : decodeRange expand off 2 =
      some [⟨.bin .cmp .q (.reg .rcx) (.reg reg), 3⟩, ⟨.jcc .b disp, 6⟩])
    (fits : off + 9 ≤ expand.image.size) :
    RangeReady expand base authority off s [⟨.bin .cmp .q (.reg .rcx) (.reg reg), 3⟩, ⟨.jcc .b disp, 6⟩] := by
  refine range_ready_of_events decoded (by decide +kernel) fits ?_
    (fun i hi => ⟨(code i hi).1, (code i hi).2.1⟩) ?_ ?_ ?_
  · intro i seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact ⟨.scalar ⟨.bin .cmp .q (.reg .rcx) (.reg reg), rfl⟩, by change 0 < 3; decide⟩
    · exact ⟨.scalar ⟨.branch .b disp, rfl⟩, by change 0 < 6; decide⟩
  · simp only [rangeStates, rangeAddresses, List.map_cons, List.map_nil, compare_reg, live, pc]
  · simp [rangeStates, compare_reg, live, direction, Flags.sub, Flags.fromResult]
  · simp [rangeEvents, localAccesses, dataAccesses, operandAccess, compare_reg, live]

private theorem expand_fetched {base : Val} {authority : Authority} {s out : Cpu} {off : Nat} {ops : List Instr}
    (ready : RangeReady expand base authority off s ops)
    (text : ExpandTextRights base authority) (loaded : expand.Loaded (routineAddress base expand) s.mem.read)
    (effect : X86.run ops s = out) :
    LinkedExecution base authority s (rangeEvents ops s) out :=
  effect ▸ linked_ready_range_executes expand base authority off s ops (by simp [localBodies]) loaded
    (fun i hi => (text i hi).2.2) ready

theorem expand_length_fetched {base : Val} {authority : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0xe#64) (live : s.ms = none) (direction : s.flags.df = false)
    (text : ExpandTextRights base authority) (loaded : expand.Loaded (routineAddress base expand) s.mem.read)
    (rd : ReadWord authority (s.regs.get .rdx)) :
    LinkedExecution base authority s (rangeEvents lengthCode s) (lengthState s) :=
  expand_fetched (length_ready s pc live direction text rd) text loaded
    (length_model s live (by rw [pc, BitVec.add_assoc]; exact (text 0x1d0 (by decide)).1))

theorem expand_scratch_fetched {base : Val} {authority : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0x23#64) (live : s.ms = none) (direction : s.flags.df = false)
    (text : ExpandTextRights base authority) (loaded : expand.Loaded (routineAddress base expand) s.mem.read)
    (scratch : ReadWord authority (s.regs.get .rcx))
    (info : ReadWord authority (s.regs.get .rsi + 16#64)) :
    LinkedExecution base authority s (rangeEvents scratchCode s) (scratchState s) :=
  expand_fetched (scratch_ready s pc live direction text scratch info) text loaded
    (scratch_model s live (by rw [pc, BitVec.add_assoc]; exact (text 0x1d0 (by decide)).1))

theorem expand_output_fetched {base : Val} {authority : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0x4f#64) (live : s.ms = none) (direction : s.flags.df = false)
    (text : ExpandTextRights base authority) (loaded : expand.Loaded (routineAddress base expand) s.mem.read)
    (rd : ReadWord authority (s.regs.get .r13)) :
    LinkedExecution base authority s (rangeEvents outputCode s) (outputState s) :=
  expand_fetched (output_ready s pc live direction text rd) text loaded
    (output_model s live (by rw [pc, BitVec.add_assoc]; exact (text 0x1d0 (by decide)).1))

theorem expand_scratch_count_fetched {base : Val} {authority : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0x46#64) (live : s.ms = none) (direction : s.flags.df = false)
    (text : ExpandTextRights base authority) (loaded : expand.Loaded (routineAddress base expand) s.mem.read) :
    LinkedExecution base authority s (rangeEvents scratchCheck s) (countState s .rbx 394) :=
  expand_fetched (count_ready s .rbx 385 pc live direction text decodedScratchCheck (by decide)) text loaded
    (scratch_count_model s live (by rw [pc, BitVec.add_assoc]; exact (text 0x1d0 (by decide)).1))

theorem expand_output_count_fetched {base : Val} {authority : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0x5d#64) (live : s.ms = none) (direction : s.flags.df = false)
    (text : ExpandTextRights base authority) (loaded : expand.Loaded (routineAddress base expand) s.mem.read) :
    LinkedExecution base authority s (rangeEvents outputCheck s) (countState s .r14 371) :=
  expand_fetched (count_ready s .r14 362 pc live direction text decodedOutputCheck (by decide)) text loaded
    (output_count_model s live (by rw [pc, BitVec.add_assoc]; exact (text 0x1d0 (by decide)).1))

theorem length_events (s : Cpu) (live : s.ms = none) :
    rangeEvents lengthCode s =
      staticEvents s.rip lengthCode [[⟨false, s.regs.get .rdx, 8⟩], [], [], []] := by
  simp (config := {decide := true}) only [lengthCode, rangeEvents, staticEvents, rangeAddresses,
    List.zip_cons_cons, List.zip_nil_left, load, mov_status, compare_imm, live,
    localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, Option.getD_some, if_false,
    show (0 : Val) = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero, List.nil_append, List.append_nil]

theorem scratch_events (s : Cpu) (live : s.ms = none) :
    rangeEvents scratchCode s =
      staticEvents s.rip scratchCode [[], [], [], [],
        [⟨false, s.regs.get .rsi + 16#64, 8⟩], [⟨false, s.regs.get .rcx, 8⟩], [], []] := by
  simp (config := {decide := true}) only [scratchCode, rangeEvents, staticEvents, rangeAddresses,
    List.zip_cons_cons, List.zip_nil_left, load, mov_status, move_reg, subtract, live,
    localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, Option.getD_some, if_false,
    show (0 : Val) = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero, Regs.get_set_same, Regs.get_set_ne,
    List.nil_append, List.append_nil, show (16 : Val) = 16#64 from rfl]

theorem capacity_events (s : Cpu) (live : s.ms = none) :
    rangeEvents outputCode s =
      staticEvents s.rip outputCode [[⟨false, s.regs.get .r13, 8⟩], [], []] := by
  simp (config := {decide := true}) only [outputCode, rangeEvents, staticEvents, rangeAddresses,
    List.zip_cons_cons, List.zip_nil_left, load, subtract, live,
    localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, Size.bytes, Option.getD_some, if_false,
    show (0 : Val) = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero, List.nil_append, List.append_nil]

theorem count_check_events (s : Cpu) (r : GPR) (disp : Val) (live : s.ms = none) :
    let code : List Instr := [⟨.bin .cmp .q (.reg .rcx) (.reg r), 3⟩, ⟨.jcc .b disp, 6⟩]
    rangeEvents code s = staticEvents s.rip code [[], []] := by
  simp only [rangeEvents, staticEvents, rangeAddresses, List.zip_cons_cons, List.zip_nil_left,
    compare_reg, live, localAccesses, dataAccesses, operandAccess, Option.getD_some, if_false, List.nil_append]

end Crypto.HKDFSHA256.X86_64
