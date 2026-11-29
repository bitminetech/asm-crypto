import Proofs.HKDFSHA256.X86ExpandGuard
import Proofs.HMACSHA256.X86Pad

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (routineAddress decodeRange LinkedExecution RangeReady rangeStates
  rangeAddresses rangeEvents range_ready_of_events linked_ready_range_executes localBodies localAccesses
  ReadWord WriteWord word_rights load_word q_trunc)
open scoped Crypto.HMACSHA256.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 5400000

def seedHeaderCode : List Instr := [
  ⟨.mov .q (.mem {base := some .r13, disp := 8#64}) (.imm 24#64), 8⟩,
  ⟨.mov .q (.mem {base := some .r13, disp := 16#64}) (.reg .r14), 4⟩,
  ⟨.mov .q (.reg .rax) (.mem {base := some .r12}), 4⟩,
  ⟨.bin .sub .q (.reg .rax) (.imm 8#64), 4⟩,
  ⟨.mov .q (.mem {base := some .r12, disp := 8#64}) (.reg .rax), 5⟩]

def seedCounterCode : List Instr := [
  ⟨.mov .d (.reg .r15) (.imm 1#64), 6⟩,
  ⟨.mov .q (.mem {base := some .rsp, disp := 96#64}) (.imm 0#64), 9⟩]

theorem seed_header_decoded : decodeRange expand 0x82 5 = some seedHeaderCode := by decide +kernel
theorem seed_counter_decoded : decodeRange expand 0x9b 2 = some seedCounterCode := by decide +kernel

theorem store_imm (s : Cpu) (base : GPR) (disp value : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some base, disp := disp}) (.imm value), len⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.get base + disp) value, rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, q_trunc]

theorem store_reg (s : Cpu) (base src : GPR) (disp : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some base, disp := disp}) (.reg src), len⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.get base + disp) (s.regs.get src), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.writeMem, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset]

theorem subtract_imm (s : Cpu) (dst : GPR) (value : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg dst) (.imm value), len⟩ s =
      {s with
        regs := s.regs.set dst (s.regs.get dst - value)
        flags := Flags.sub .q (s.regs.get dst) value s.flags
        rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.subResult, q_trunc]

theorem move_seed_counter (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .r15) (.imm 1#64), 6⟩ s =
      {s with regs := s.regs.set .r15 1#64, rip := s.rip + 6#64} := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc]
  rfl

def seedOutput (s : Cpu) : Mem :=
  (s.mem.writeSize .q (s.regs.get .r13 + 8#64) 24#64).writeSize .q
    (s.regs.get .r13 + 16#64) (s.regs.get .r14)

def seedHeaderState (s : Cpu) : Cpu :=
  let raw := (seedOutput s).readSize .q (s.regs.get .r12)
  let sub := raw - 8#64
  {s with
    regs := (s.regs.set .rax raw).set .rax sub
    flags := Flags.sub .q raw 8#64 s.flags
    mem := (seedOutput s).writeSize .q (s.regs.get .r12 + 8#64) sub
    rip := s.rip + 25#64}

def seedCounterState (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .r15 1#64
    mem := s.mem.writeSize .q (s.regs.get .rsp + 96#64) 0#64
    rip := s.rip + 15#64}

theorem seed_header_effect (s : Cpu) (live : s.ms = none) : X86.run seedHeaderCode s = seedHeaderState s := by
  simp (config := {decide := true}) only [seedHeaderCode, seedHeaderState, seedOutput, X86.run, List.foldl_cons,
    List.foldl_nil, live, store_imm, store_reg, load_word, subtract_imm, Regs.get_set_ne, Regs.get_set_same,
    show (0 : Val) = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc]
  rfl

theorem seed_counter_effect (s : Cpu) (live : s.ms = none) : X86.run seedCounterCode s = seedCounterState s := by
  simp (config := {decide := true}) only [seedCounterCode, seedCounterState, X86.run, List.foldl_cons,
    List.foldl_nil, live, move_seed_counter, store_imm, Regs.get_set_ne, BitVec.add_assoc]
  rfl

theorem seed_header_fetched {base : Val} {au : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0x82#64) (live : s.ms = none) (df : s.flags.df = false)
    (image : expand.Loaded (routineAddress base expand) s.mem.read) (text : ExpandTextRights base au)
    (offset : WriteWord au (s.regs.get .r13 + 8#64)) (count : WriteWord au (s.regs.get .r13 + 16#64))
    (cap : ReadWord au (s.regs.get .r12)) (room : WriteWord au (s.regs.get .r12 + 8#64)) :
    LinkedExecution base au s (rangeEvents seedHeaderCode s) (seedHeaderState s) := by
  have ready : RangeReady expand base au 0x82 s seedHeaderCode := by
    refine range_ready_of_events seed_header_decoded (by decide +kernel) (by decide +kernel) ?_
      (fun i hi => ⟨(text i hi).1, (text i hi).2.1⟩) ?_ ?_ ?_
    · unfold seedHeaderCode
      hmac_x86_known
    · simp only [seedHeaderCode, rangeStates, rangeAddresses, List.map_cons, List.map_nil, store_imm,
        store_reg, load_word, subtract_imm, live, pc, BitVec.add_assoc]
    · simp [seedHeaderCode, rangeStates, store_imm, store_reg, load_word, subtract_imm, live, df, Flags.sub, Flags.fromResult]
    · intro e observed a present p hit
      have together := And.intro observed present
      simp (config := {decide := true}) only [seedHeaderCode, rangeEvents, localAccesses, dataAccesses, operandAccess,
        Ea.addr, Ea.offset, live, store_imm, store_reg, load_word, subtract_imm, Regs.get_set_ne,
        BitVec.add_zero, BitVec.zero_add, List.cons_append, List.nil_append, List.append_nil, Option.getD_some,
        List.mem_cons, List.not_mem_nil, Bool.false_eq_true, if_false, or_false] at together
      rcases together with ⟨atWord | atWord | atWord | atWord | atWord, present⟩ <;> rw [atWord] at present
      · obtain rfl := List.mem_singleton.mp present
        apply word_rights au true _ offset p
        simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using hit
      · obtain rfl := List.mem_singleton.mp present
        apply word_rights au true _ count p
        simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using hit
      · obtain rfl := List.mem_singleton.mp present
        apply word_rights au false _ cap p
        simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using hit
      · exact False.elim (List.not_mem_nil present)
      · obtain rfl := List.mem_singleton.mp present
        apply word_rights au true _ room p
        simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using hit
  rw [← seed_header_effect s live]
  exact linked_ready_range_executes expand base au 0x82 s seedHeaderCode
    (by simp [localBodies]) image (fun i hi => (text i hi).2.2) ready

theorem seed_counter_fetched {base : Val} {au : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0x9b#64) (live : s.ms = none) (df : s.flags.df = false)
    (image : expand.Loaded (routineAddress base expand) s.mem.read) (text : ExpandTextRights base au)
    (progress : WriteWord au (s.regs.get .rsp + 96#64)) :
    LinkedExecution base au s (rangeEvents seedCounterCode s) (seedCounterState s) := by
  have ready : RangeReady expand base au 0x9b s seedCounterCode := by
    refine range_ready_of_events seed_counter_decoded (by decide +kernel) (by decide +kernel) ?_
      (fun i hi => ⟨(text i hi).1, (text i hi).2.1⟩) ?_ ?_ ?_
    · unfold seedCounterCode
      hmac_x86_known
    · simp only [seedCounterCode, rangeStates, rangeAddresses, List.map_cons, List.map_nil,
        move_seed_counter, live, pc, BitVec.add_assoc]
    · simp [seedCounterCode, rangeStates, move_seed_counter, live, df]
    · intro e observed a present p hit
      have together := And.intro observed present
      simp (config := {decide := true}) only [seedCounterCode, rangeEvents, localAccesses, dataAccesses, operandAccess,
        Ea.addr, Ea.offset, live, move_seed_counter, Regs.get_set_ne, List.cons_append, List.nil_append, List.append_nil,
        BitVec.add_zero, BitVec.zero_add, Option.getD_some, List.mem_cons, List.not_mem_nil, Bool.false_eq_true, if_false, or_false] at together
      rcases together with ⟨found | found, present⟩ <;> rw [found] at present
      · exact False.elim (List.not_mem_nil present)
      · obtain rfl := List.mem_singleton.mp present
        apply word_rights au true _ progress p
        simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using hit
  rw [← seed_counter_effect s live]
  exact linked_ready_range_executes expand base au 0x9b s seedCounterCode
    (by simp [localBodies]) image (fun i hi => (text i hi).2.2) ready

end Crypto.HKDFSHA256.X86_64
