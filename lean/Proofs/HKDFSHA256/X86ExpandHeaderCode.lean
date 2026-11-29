import Proofs.HKDFSHA256.X86ExpandLoopCode

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (routineAddress LinkedExecution RangeReady rangeStates
  rangeAddresses rangeEvents range_ready_of_events linked_ready_range_executes localBodies localAccesses
  WriteWord word_rights)
open scoped Crypto.HMACSHA256.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

theorem tag_fetched {base : Val} {au : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0xb5#64) (live : s.ms = none) (df : s.flags.df = false)
    (image : expand.Loaded (routineAddress base expand) s.mem.read) (text : ExpandTextRights base au)
    (write : canonical (tagPointer s) = true ∧ au.writable (tagPointer s)) :
    LinkedExecution base au s (rangeEvents tagCode s) (tagState s) := by
  have target : canonical (s.rip + 43#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact (text 0xe0 (by decide +kernel)).1
  have ready : RangeReady expand base au 0xb5 s tagCode := by
    refine range_ready_of_events tag_decoded (by decide +kernel) (by decide +kernel) ?_
      (fun j hj => ⟨(text j hj).1, (text j hj).2.1⟩) ?_ ?_ ?_
    · unfold tagCode
      hmac_x86_known
    · have store := fun t h => store_tag_byte t h
      have compare := fun t h => compare_counter t h
      change (rangeStates [tagCode[0], tagCode[1], tagCode[2], tagCode[3]] s).map Cpu.rip = _
      simp only [rangeStates, rangeAddresses, List.map_cons, List.map_nil, lea_reg,
        show tagCode[0] = ⟨.lea .q .rax {base := some .r12, disp := 128#64}, 8⟩ from rfl,
        store, compare, live, pc, BitVec.add_assoc]
      simp only [tagCode, rangeAddresses, BitVec.add_assoc]
    · change ∀ t ∈ rangeStates [tagCode[0], tagCode[1], tagCode[2], tagCode[3]] s, t.ms = none ∧ t.flags.df = false
      simp [rangeStates, show tagCode[0] = ⟨.lea .q .rax {base := some .r12, disp := 128#64}, 8⟩ from rfl,
        lea_reg, store_tag_byte, compare_counter, live, df, Flags.sub, Flags.fromResult]
    · intro e observed access seen p hit
      have a0 : tagCode[0] = ⟨.lea .q .rax {base := some .r12, disp := 128#64}, 8⟩ := rfl
      have a1 : tagCode[1] = ⟨.mov .b (.mem {base := some .rax, index := some .rbx}) (.reg .r15), 4⟩ := rfl
      have a2 : tagCode[2] = ⟨.bin .cmp .q (.reg .r15) (.imm 1#64), 4⟩ := rfl
      have a3 : tagCode[3] = ⟨.jcc .ne 25#64, 2⟩ := rfl
      have seen0 := And.intro observed seen
      change e ∈ rangeEvents [tagCode[0], tagCode[1], tagCode[2], tagCode[3]] s ∧ access ∈ e.2.2 at seen0
      simp only [rangeEvents, lea_reg _ _ _ _ _ live, store_tag_byte, compare_counter, live,
        a0, a1, a2, a3, localAccesses, dataAccesses, operandAccess,
        List.cons_append, List.nil_append, List.append_nil, Option.getD_some, List.mem_cons,
        List.not_mem_nil, or_false] at seen0
      rcases seen0 with ⟨found | found | found | found, seen⟩ <;> rw [found] at seen
      all_goals try exact False.elim (List.not_mem_nil seen)
      obtain rfl := List.mem_singleton.mp seen
      obtain ⟨index, bound, rfl⟩ := hit
      have zero : index = 0 := by change index < 1 at bound; omega
      subst index
      simpa (config := {decide := true}) only [Ea.addr, Ea.offset, Regs.get_set_same, Regs.get_set_ne,
        tagPointer, BitVec.add_assoc, show Scale.s1.toVal = 1#64 from rfl, BitVec.mul_one,
        show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using write
  rw [← tag_effect s live target]
  exact linked_ready_range_executes expand base au 0xb5 s tagCode (by simp [localBodies]) image
    (fun j hj => (text j hj).2.2) ready

private theorem header_range_ready {base : Val} {au : Authority} {off : Nat} (s : Cpu) (first : Bool)
    (pc : s.rip = routineAddress base expand + BitVec.ofNat 64 off)
    (live : s.ms = none) (df : s.flags.df = false) (text : ExpandTextRights base au)
    (decoded : Crypto.HMACSHA256.X86_64.decodeRange expand off 3 = some (headerCode first))
    (fits : off + 18 ≤ expand.image.size)
    (offset : WriteWord au (s.regs.get .r12 + 16#64))
    (count : WriteWord au (s.regs.get .r12 + 24#64)) :
    RangeReady expand base au off s (headerCode first) := by
  have len : ((headerCode first).map Instr.len).sum = 18 := rfl
  refine range_ready_of_events decoded (by decide +kernel) (by rwa [len]) ?_
    (fun j hj => ⟨(text j hj).1, (text j hj).2.1⟩) ?_ ?_ ?_
  · cases first <;> unfold headerCode <;> hmac_x86_known
  · simp only [headerCode, rangeStates, rangeAddresses, List.map_cons, List.map_nil, store_imm,
      lea_reg, live, pc, BitVec.add_assoc]
  · simp [headerCode, rangeStates, store_imm, lea_reg, live, df]
  · intro e observed access seen p hit
    have both := And.intro observed seen
    simp (config := {decide := true}) only [headerCode, rangeEvents, localAccesses, dataAccesses, operandAccess,
      Ea.addr, Ea.offset, live, store_imm, lea_reg, Regs.get_set_ne, List.cons_append, List.nil_append, List.append_nil,
      Option.getD_some, List.mem_cons, List.not_mem_nil, Bool.false_eq_true, if_false, or_false] at both
    rcases both with ⟨found | found | found, seen⟩ <;> rw [found] at seen
    · obtain rfl := List.mem_singleton.mp seen
      apply word_rights au true _ offset p
      simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using hit
    · exact False.elim (List.not_mem_nil seen)
    · obtain rfl := List.mem_singleton.mp seen
      apply word_rights au true _ count p
      simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using hit

theorem header_fetched {base : Val} {au : Authority} (s : Cpu) (first : Bool)
    (pc : s.rip = routineAddress base expand + (if first then 0xc7#64 else 0xe0#64))
    (live : s.ms = none) (df : s.flags.df = false)
    (image : expand.Loaded (routineAddress base expand) s.mem.read) (text : ExpandTextRights base au)
    (offset : WriteWord au (s.regs.get .r12 + 16#64))
    (count : WriteWord au (s.regs.get .r12 + 24#64)) :
    LinkedExecution base au s (rangeEvents (headerCode first) s) (headerState s first) := by
  rw [← header_effect s first live]
  cases first
  · exact linked_ready_range_executes expand base au 0xe0 s (headerCode false) (by simp [localBodies]) image
      (fun j hj => (text j hj).2.2)
      (header_range_ready s false pc live df text later_header_decoded (by decide +kernel) offset count)
  · exact linked_ready_range_executes expand base au 0xc7 s (headerCode true) (by simp [localBodies]) image
      (fun j hj => (text j hj).2.2)
      (header_range_ready s true pc live df text first_header_decoded (by decide +kernel) offset count)

theorem first_pad_fetched {base : Val} {au : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0xd9#64) (live : s.ms = none) (df : s.flags.df = false)
    (image : expand.Loaded (routineAddress base expand) s.mem.read) (text : ExpandTextRights base au) :
    LinkedExecution base au s (rangeEvents firstPadCode s) (firstPadState s) := by
  have target : canonical (s.rip + 70#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact (text 0x11f (by decide +kernel)).1
  have ready : RangeReady expand base au 0xd9 s firstPadCode := by
    refine range_ready_of_events first_pad_decoded (by decide +kernel) (by decide +kernel) ?_
      (fun j hj => ⟨(text j hj).1, (text j hj).2.1⟩) ?_ ?_ ?_
    · unfold firstPadCode
      hmac_x86_known
    · simp only [firstPadCode, rangeStates, rangeAddresses, List.map_cons, List.map_nil,
        lea_reg, live, pc, BitVec.add_assoc]
    · simp [firstPadCode, rangeStates, lea_reg, live, df]
    · intro e observed access seen
      have both := And.intro observed seen
      simp only [firstPadCode, rangeEvents, localAccesses, dataAccesses, lea_reg, live, Option.getD_some,
        List.mem_cons, List.not_mem_nil, or_false] at both
      rcases both with ⟨found | found, seen⟩ <;> rw [found] at seen <;>
        exact False.elim (List.not_mem_nil seen)
  rw [← first_pad_effect s live target]
  exact linked_ready_range_executes expand base au 0xd9 s firstPadCode (by simp [localBodies]) image
    (fun j hj => (text j hj).2.2) ready

theorem mask_fetched {base : Val} {au : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0x11f#64) (live : s.ms = none) (df : s.flags.df = false)
    (image : expand.Loaded (routineAddress base expand) s.mem.read) (text : ExpandTextRights base au) :
    LinkedExecution base au s (rangeEvents maskCode s) (maskState s) := by
  have ready : RangeReady expand base au 0x11f s maskCode := by
    refine range_ready_of_events mask_decoded (by decide +kernel) (by decide +kernel) ?_
      (fun j hj => ⟨(text j hj).1, (text j hj).2.1⟩) ?_ ?_ ?_
    · unfold maskCode
      hmac_x86_known
    · simp only [maskCode, rangeStates, rangeAddresses, List.map_cons, List.map_nil, pc]
    · simp [maskCode, rangeStates, live, df]
    · intro e observed access seen
      have onlyEvent := List.mem_singleton.mp observed
      rw [onlyEvent] at seen
      exact False.elim (List.not_mem_nil seen)
  rw [← mask_effect s live]
  exact linked_ready_range_executes expand base au 0x11f s maskCode (by simp [localBodies]) image
    (fun j hj => (text j hj).2.2) ready

end Crypto.HKDFSHA256.X86_64
