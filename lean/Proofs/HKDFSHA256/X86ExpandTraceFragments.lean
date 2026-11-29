import Proofs.HKDFSHA256.X86ExpandPrevious
import Proofs.HKDFSHA256.X86ExpandCalls

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64
open Crypto.HMACSHA256.X86_64 (staticEvents rangeEvents rangeAddresses localAccesses
  load_word load_argument_word move_reg)

set_option maxRecDepth 8192
set_option maxHeartbeats 4600000

theorem loop_events (s : Cpu) (live : s.ms = none) :
    rangeEvents loopCode s = staticEvents s.rip loopCode [[⟨false, s.regs.get .rsp + 96#64, 8⟩], []] := by
  simp (config := {decide := true}) only [loopCode, staticEvents, rangeEvents, rangeAddresses,
    List.zip_cons_cons, List.zip_nil_left, compare_mem_reg, live, localAccesses, dataAccesses, operandAccess,
    Ea.addr, Ea.offset, Size.bytes, Option.getD_some, if_false, List.nil_append, List.append_nil,
    show (0 : Val) = 0#64 from rfl, BitVec.add_zero]

theorem tag_events (s : Cpu) (live : s.ms = none) :
    rangeEvents tagCode s = staticEvents s.rip tagCode [[], [⟨true, tagPointer s, 1⟩], [], []] := by
  have a0 : tagCode[0] = ⟨.lea .q .rax {base := some .r12, disp := 128#64}, 8⟩ := rfl
  have a1 : tagCode[1] = ⟨.mov .b (.mem {base := some .rax, index := some .rbx}) (.reg .r15), 4⟩ := rfl
  have a2 : tagCode[2] = ⟨.bin .cmp .q (.reg .r15) (.imm 1#64), 4⟩ := rfl
  have a3 : tagCode[3] = ⟨.jcc .ne 25#64, 2⟩ := rfl
  change rangeEvents [tagCode[0], tagCode[1], tagCode[2], tagCode[3]] s =
    staticEvents s.rip [tagCode[0], tagCode[1], tagCode[2], tagCode[3]] [[], [⟨true, tagPointer s, 1⟩], [], []]
  simp only [rangeEvents, a0, lea_reg _ _ _ _ _ live, store_tag_byte, compare_counter, live]
  simp (config := {decide := true}) only [staticEvents, rangeAddresses,
    List.zip_cons_cons, List.zip_nil_left, a0, a1, a2, a3, localAccesses, dataAccesses, operandAccess, List.cons_append, List.nil_append,
    List.append_nil, Option.getD_some, if_false, Ea.addr, Ea.offset, Regs.get_set_same, Regs.get_set_ne,
    tagPointer, Size.bytes, show Scale.s1.toVal = 1#64 from rfl, BitVec.mul_one,
    show (0 : Val) = 0#64 from rfl, BitVec.add_zero]

theorem header_events (s : Cpu) (first : Bool) (live : s.ms = none) :
    rangeEvents (headerCode first) s = staticEvents s.rip (headerCode first)
      [[⟨true, s.regs.get .r12 + 16#64, 8⟩], [], [⟨true, s.regs.get .r12 + 24#64, 8⟩]] := by
  simp (config := {decide := true}) only [headerCode, staticEvents, rangeEvents, rangeAddresses,
    List.zip_cons_cons, List.zip_nil_left, store_imm, lea_reg, live, localAccesses, dataAccesses,
    operandAccess, Ea.addr, Ea.offset, Size.bytes, Option.getD_some, if_false, List.cons_append, List.nil_append,
    List.append_nil, Regs.get_set_ne, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]

theorem first_pad_events (s : Cpu) (live : s.ms = none) :
    rangeEvents firstPadCode s = staticEvents s.rip firstPadCode [[], []] := by
  simp only [firstPadCode, staticEvents, rangeEvents, rangeAddresses, List.zip_cons_cons, List.zip_nil_left,
    lea_reg, live, localAccesses, dataAccesses, Option.getD_some]

theorem previous_events (s : Cpu) (live : s.ms = none) :
    rangeEvents previousCode s = staticEvents s.rip previousCode
      [[⟨false, s.regs.get .rsp + 64#64, 8⟩], [⟨true, s.regs.get .r12 + 96#64, 8⟩],
       [⟨false, s.regs.get .rsp + 72#64, 8⟩], [⟨true, s.regs.get .r12 + 104#64, 8⟩],
       [⟨false, s.regs.get .rsp + 80#64, 8⟩], [⟨true, s.regs.get .r12 + 112#64, 8⟩],
       [⟨false, s.regs.get .rsp + 88#64, 8⟩], [⟨true, s.regs.get .r12 + 120#64, 8⟩], []] := by
  have index : List.range 4 = [0, 1, 2, 3] := by decide
  simp (config := {decide := true}) only [previousCode, index, List.flatMap_cons, List.flatMap_nil,
    staticEvents, rangeEvents, rangeAddresses, List.zip_cons_cons, List.zip_nil_left, load_word, store_reg,
    live, localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, Regs.get_set_ne, List.cons_append,
    List.nil_append, List.append_nil, Option.getD_some, if_false, show (0 : Val) = 0#64 from rfl, BitVec.add_zero, Size.bytes] <;> rfl

theorem key_call_events (s : Cpu) (live : s.ms = none) :
    rangeEvents keyCallCode s = staticEvents s.rip keyCallCode [[], [⟨true, s.regs.get .rsp - 8#64, 8⟩]] := by
  simp (config := {decide := true}) only [keyCallCode, staticEvents, rangeEvents, rangeAddresses,
    List.zip_cons_cons, List.zip_nil_left, move_reg, live, localAccesses, dataAccesses, operandAccess,
    Option.getD_some, Regs.get_set_ne, List.nil_append]

theorem finish_call_events (s : Cpu) (live : s.ms = none) :
    rangeEvents finishCallCode s =
      staticEvents s.rip finishCallCode [[], [], [], [⟨true, s.regs.get .rsp - 8#64, 8⟩]] := by
  simp (config := {decide := true}) only [finishCallCode, staticEvents, rangeEvents, rangeAddresses,
    List.zip_cons_cons, List.zip_nil_left, lea_reg, move_reg, live, localAccesses, dataAccesses, operandAccess,
    Option.getD_some, Regs.get_set_ne, List.nil_append]

theorem info_events (s : Cpu) (live : s.ms = none) :
    rangeEvents infoCode s = staticEvents s.rip infoCode [[⟨false, s.regs.get .rbp + 8#64, 8⟩], [], [], []] := by
  simp (config := {decide := true}) only [infoCode, staticEvents, rangeEvents, rangeAddresses,
    List.zip_cons_cons, List.zip_nil_left, load_argument_word, lea_reg, add_reg, move_reg, live, localAccesses,
    dataAccesses, operandAccess, Option.getD_some, Ea.addr, Ea.offset, List.nil_append, List.append_nil, Size.bytes,
    show (0 : Val) = 0#64 from rfl, BitVec.add_zero, if_false]

theorem seed_header_events (s : Cpu) (live : s.ms = none) :
    rangeEvents seedHeaderCode s = staticEvents s.rip seedHeaderCode [
      [⟨true, s.regs.get .r13 + 8#64, 8⟩], [⟨true, s.regs.get .r13 + 16#64, 8⟩],
      [⟨false, s.regs.get .r12, 8⟩], [], [⟨true, s.regs.get .r12 + 8#64, 8⟩]] := by
  simp (config := {decide := true}) only [seedHeaderCode, staticEvents, rangeEvents, rangeAddresses,
    List.zip_cons_cons, List.zip_nil_left, store_imm, store_reg, load_word, subtract_imm, live, localAccesses,
    dataAccesses, operandAccess, Option.getD_some, Ea.addr, Ea.offset, List.nil_append, List.append_nil,
    List.cons_append, Size.bytes, if_false, Regs.get_set_ne, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]

theorem seed_counter_events (s : Cpu) (live : s.ms = none) :
    rangeEvents seedCounterCode s = staticEvents s.rip seedCounterCode [[], [⟨true, s.regs.get .rsp + 96#64, 8⟩]] := by
  simp (config := {decide := true}) only [seedCounterCode, staticEvents, rangeEvents, rangeAddresses,
    List.zip_cons_cons, List.zip_nil_left, move_seed_counter, live, localAccesses, dataAccesses, operandAccess,
    Option.getD_some, Ea.addr, Ea.offset, List.nil_append, List.append_nil, Size.bytes, if_false, Regs.get_set_ne,
    show (0 : Val) = 0#64 from rfl, BitVec.add_zero]

end Crypto.HKDFSHA256.X86_64
