import Proofs.HKDFSHA256.X86ExpandSeedCode
import Proofs.HKDFSHA256.X86ExpandInfoCode

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.X86_64 (routineAddress decodeRange LinkedExecution RangeReady rangeStates
  rangeAddresses rangeEvents range_ready_of_events linked_ready_range_executes localBodies localAccesses
  ReadWord WriteWord word_rights q_trunc)
open scoped Crypto.HMACSHA256.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 5400000

def loopCode : List Instr := [
  ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 96#64}) (.reg .r14), 5⟩,
  ⟨.jcc .ae 278#64, 6⟩]

def tagCode : List Instr := [
  ⟨.lea .q .rax {base := some .r12, disp := 128#64}, 8⟩,
  ⟨.mov .b (.mem {base := some .rax, index := some .rbx}) (.reg .r15), 4⟩,
  ⟨.bin .cmp .q (.reg .r15) (.imm 1#64), 4⟩,
  ⟨.jcc .ne 25#64, 2⟩]

def headerCode (first : Bool) : List Instr :=
  [⟨.mov .q (.mem {base := some .r12, disp := 16#64}) (.imm (if first then 56#64 else 24#64)), 9⟩,
   ⟨.lea .q .rax {base := some .rbx, disp := if first then 65#64 else 97#64}, 4⟩,
   ⟨.mov .q (.mem {base := some .r12, disp := 24#64}) (.reg .rax), 5⟩]

def firstPadCode : List Instr := [
  ⟨.lea .q .rdi {base := some .r12, disp := 64#64}, 5⟩, ⟨.jmp (.rel 63#64), 2⟩]

def previousCode : List Instr :=
  (List.range 4).flatMap (fun i =>
    [⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := BitVec.ofNat 64 (64 + 8 * i)}), 5⟩,
     ⟨.mov .q (.mem {base := some .r12, disp := BitVec.ofNat 64 (96 + 8 * i)}) (.reg .rax), 5⟩]) ++
  [⟨.lea .q .rdi {base := some .r12, disp := 32#64}, 5⟩]

def maskCode : List Instr := [⟨.mov .q (.reg .r8) (.imm 0x3636363636363636#64), 10⟩]

theorem loop_decoded : decodeRange expand 0xaa 2 = some loopCode := by decide +kernel
theorem tag_decoded : decodeRange expand 0xb5 4 = some tagCode := by decide +kernel
theorem first_header_decoded : decodeRange expand 0xc7 3 = some (headerCode true) := by decide +kernel
theorem later_header_decoded : decodeRange expand 0xe0 3 = some (headerCode false) := by decide +kernel
theorem first_pad_decoded : decodeRange expand 0xd9 2 = some firstPadCode := by decide +kernel
theorem previous_decoded : decodeRange expand 0xf2 9 = some previousCode := by decide +kernel
theorem mask_decoded : decodeRange expand 0x11f 1 = some maskCode := by decide +kernel

def loopState (s : Cpu) : Cpu :=
  let done := s.mem.readSize .q (s.regs.get .rsp + 96#64)
  let len := s.regs.get .r14
  {s with
    flags := Flags.sub .q done len s.flags
    rip := s.rip + (if len.toNat ≤ done.toNat then 289#64 else 11#64)}

theorem compare_mem_reg (s : Cpu) (base src : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.mem {base := some base, disp := off}) (.reg src), len⟩ s =
      {s with
        flags := Flags.sub .q (s.mem.readSize .q (s.regs.get base + off)) (s.regs.get src) s.flags
        rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem,
    Cpu.getReg, Cpu.setRip, Cpu.setFlags, Ea.addr, Ea.offset]

theorem branch_above_eq (s : Cpu) (disp : Val) (live : s.ms = none)
    (target : canonical (s.rip + 6#64 + disp) = true) :
    step ⟨.jcc .ae disp, 6⟩ s =
      {s with rip := if !s.flags.cf then s.rip + 6#64 + disp else s.rip + 6#64} := by
  simp [step, Cpu.stopped, live, Cc.eval, Cpu.setRipChecked, Cpu.setRip, target]
  split <;> rfl

theorem loop_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 289#64) = true) :
    X86.run loopCode s = loopState s := by
  simp only [loopCode, X86.run, List.foldl_cons, List.foldl_nil]
  rw [compare_mem_reg _ _ _ _ _ live, branch_above_eq]
  · simp only [loopState, Flags.sub, Flags.fromResult, Flags.subCF, Value.uval, q_trunc, BitVec.add_assoc,
      Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    split <;> rfl
  · exact live
  · simpa only [BitVec.add_assoc] using target

def tagPointer (s : Cpu) : Val := s.regs.get .r12 + 128#64 + s.regs.get .rbx

def tagState (s : Cpu) : Cpu :=
  let ctr := s.regs.get .r15
  {s with
    regs := s.regs.set .rax (s.regs.get .r12 + 128#64)
    mem := s.mem.write (tagPointer s) (ctr.setWidth 8)
    flags := Flags.sub .q ctr 1#64 s.flags
    rip := s.rip + (if ctr = 1#64 then 18#64 else 43#64)}

theorem store_tag_byte (s : Cpu) (live : s.ms = none) :
    step tagCode[1] s =
      {s with
        mem := s.mem.write (s.regs.get .rax + s.regs.get .rbx) ((s.regs.get .r15).setWidth 8)
        rip := s.rip + 4#64} := by
  simp [tagCode, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Mem.writeSize, Mem.writeN, Size.bytes, Value.trunc,
    BitVec.setWidth_setWidth_of_le]
  rw [show Scale.s1.toVal = 1#64 from rfl, BitVec.mul_one,
    show Size.b.mask.setWidth 8 = BitVec.allOnes 8 from rfl, BitVec.and_allOnes]

theorem compare_counter (s : Cpu) (live : s.ms = none) :
    step tagCode[2] s =
      {s with flags := Flags.sub .q (s.regs.get .r15) 1#64 s.flags, rip := s.rip + 4#64} := by
  simp [tagCode, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setRip, Cpu.setFlags, Flags.subResult, q_trunc]

theorem branch_next (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 27#64) = true) :
    step tagCode[3] s = {s with rip := s.rip + (if s.flags.zf then 2#64 else 27#64)} := by
  cases flag : s.flags.zf <;>
    simp [tagCode, step, Cpu.stopped, live, Cc.eval, Cpu.setRipChecked, Cpu.setRip, BitVec.add_assoc, target, flag]

theorem tag_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 43#64) = true) :
    X86.run tagCode s = tagState s := by
  change step tagCode[3] (step tagCode[2] (step tagCode[1] (step tagCode[0] s))) = _
  change step tagCode[3] (step tagCode[2] (step tagCode[1]
    (step ⟨.lea .q .rax {base := some .r12, disp := 128#64}, 8⟩ s))) = _
  rw [lea_reg _ _ _ _ _ live, store_tag_byte, compare_counter, branch_next]
  all_goals try exact live
  · have eq : ∀ ctr : Val, (ctr - 1#64 = (0 : Val)) ↔ ctr = 1#64 := by
      intro ctr
      constructor
      · intro h
        have cancel := BitVec.sub_add_cancel ctr (1#64)
        rw [h] at cancel
        exact cancel.symm
      · rintro rfl
        exact BitVec.sub_self _
    simp (config := {decide := true}) only [tagState, tagPointer, Regs.get_set_ne, Regs.get_set_same,
      Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, q_trunc, BitVec.add_assoc, beq_iff_eq, eq]
    split <;> rfl
  · simpa only [BitVec.add_assoc] using target

def headerState (s : Cpu) (first : Bool) : Cpu :=
  let n := s.regs.get .rbx + if first then 65#64 else 97#64
  {s with
    regs := s.regs.set .rax n
    mem := (s.mem.writeSize .q (s.regs.get .r12 + 16#64) (if first then 56#64 else 24#64)).writeSize .q
      (s.regs.get .r12 + 24#64) n
    rip := s.rip + 18#64}

theorem header_effect (s : Cpu) (first : Bool) (live : s.ms = none) :
    X86.run (headerCode first) s = headerState s first := by
  simp (config := {decide := true}) only [headerCode, headerState, X86.run, List.foldl_cons, List.foldl_nil,
    store_imm, lea_reg, store_reg, live, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]
  rfl

def firstPadState (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rdi (s.regs.get .r12 + 64#64), rip := s.rip + 70#64}

theorem first_pad_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 70#64) = true) :
    X86.run firstPadCode s = firstPadState s := by
  change step ⟨.jmp (.rel 63#64), 2⟩
    (step ⟨.lea .q .rdi {base := some .r12, disp := 64#64}, 5⟩ s) = firstPadState s
  rw [lea_reg _ _ _ _ _ live]
  have jump (v : Cpu) (running : v.ms = none) (safe : canonical (v.rip + 65#64) = true) :
      step ⟨.jmp (.rel 63#64), 2⟩ v = {v with rip := v.rip + 65#64} := by
    simp [step, running, Cpu.stopped, Cpu.setRipChecked, Cpu.setRip, BitVec.add_assoc,
      show (2#64 + 63#64) = 65#64 from rfl, safe]
  rw [jump]
  · simp only [firstPadState, BitVec.add_assoc]
    rfl
  · exact live
  · simpa only [BitVec.add_assoc] using target

def maskState (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .r8 0x3636363636363636#64, rip := s.rip + 10#64}

theorem mask_effect (s : Cpu) (live : s.ms = none) : X86.run maskCode s = maskState s := by
  change step ⟨.mov .q (.reg .r8) (.imm 0x3636363636363636#64), 10⟩ s = maskState s
  rw [X86.step_mov_reg_imm .q .r8 _ live, Value.writeView_q, q_trunc]
  rfl

theorem loop_fetched {base : Val} {au : Authority} (s : Cpu)
    (pc : s.rip = routineAddress base expand + 0xaa#64) (live : s.ms = none) (df : s.flags.df = false)
    (image : expand.Loaded (routineAddress base expand) s.mem.read) (text : ExpandTextRights base au)
    (read : ReadWord au (s.regs.get .rsp + 96#64)) :
    LinkedExecution base au s (rangeEvents loopCode s) (loopState s) := by
  have target : canonical (s.rip + 289#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact (text 0x1cb (by decide +kernel)).1
  have ready : RangeReady expand base au 0xaa s loopCode := by
    refine range_ready_of_events loop_decoded (by decide +kernel) (by decide +kernel) ?_
      (fun j hj => ⟨(text j hj).1, (text j hj).2.1⟩) ?_ ?_ ?_
    · unfold loopCode
      hmac_x86_known
    · simp only [loopCode, rangeStates, rangeAddresses, List.map_cons, List.map_nil,
        compare_mem_reg, live, pc, BitVec.add_assoc]
    · simp [loopCode, rangeStates, compare_mem_reg, live, df, Flags.sub, Flags.fromResult]
    · intro e observed access seen p hit
      have both := And.intro observed seen
      simp (config := {decide := true}) only [loopCode, rangeEvents, localAccesses, dataAccesses, operandAccess,
        Ea.addr, Ea.offset, live, compare_mem_reg, List.cons_append, List.nil_append, List.append_nil,
        Option.getD_some, List.mem_cons, List.not_mem_nil, Bool.false_eq_true, if_false, or_false] at both
      rcases both with ⟨found | found, seen⟩ <;> rw [found] at seen
      · obtain rfl := List.mem_singleton.mp seen
        apply word_rights au false _ read p
        simpa only [Size.bytes, show (0 : Val) = 0#64 from rfl, BitVec.add_zero] using hit
      · exact False.elim (List.not_mem_nil seen)
  rw [← loop_effect s live target]
  exact linked_ready_range_executes expand base au 0xaa s loopCode (by simp [localBodies]) image
    (fun j hj => (text j hj).2.2) ready

end Crypto.HKDFSHA256.X86_64
