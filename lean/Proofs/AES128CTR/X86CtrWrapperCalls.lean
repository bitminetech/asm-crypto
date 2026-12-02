import Proofs.AES128CTR.X86CtrWrapperEntry
import Proofs.AES128CTR.X86ExpandLeaf

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect loadWord load_word_effect immediate DataPermitted)

def wrapperExpandArgs : List Instr := [move .rdi .rbx, move .rsi .rsp]
def wrapperExpandCall : Instr := ⟨.call (.rel 0x49f#64), 5⟩

def wrapperHeaderCode : List Instr :=
  [⟨.mov .q (.mem {base := some .r13, disp := 8#64}) (.imm 24#64), 8⟩,
    ⟨.mov .q (.mem {base := some .r13, disp := 16#64}) (.reg .r14), 4⟩]

private def wrapperXorPointers : List Instr :=
  [move .rdi .rsp, move .rsi .rbp, loadWord .rdx .r12 8#64 5,
    ⟨.bin .add .q (.reg .rdx) (.reg .r12), 3⟩]

private def wrapperXorTailArgs : List Instr :=
  [⟨.lea .q .rcx {base := some .r13, disp := 24#64}, 4⟩,
    move .r8 .r14, ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩]

def wrapperXorArgs : List Instr := wrapperXorPointers ++ wrapperXorTailArgs

def wrapperXorCall : Instr := ⟨.call (.rel 0x5e6#64), 5⟩
def wrapperSuccessStatus : Instr := immediate .rax 0#64

theorem wrapper_call_code_bound :
    ((ctrInstructions.drop 18).take 3).mapM decodeChunk = some (wrapperExpandArgs ++ [wrapperExpandCall]) ∧
    ((ctrInstructions.drop 21).take 2).mapM decodeChunk = some wrapperHeaderCode ∧
    ((ctrInstructions.drop 23).take 8).mapM decodeChunk = some (wrapperXorArgs ++ [wrapperXorCall]) ∧
    ctrInstructions[31]?.bind decodeChunk = some wrapperSuccessStatus := by
  decide +kernel

def wrapperExpandEntry (s : Cpu) : Cpu := execute (wrapperExpandArgs ++ [wrapperExpandCall]) s
def wrapperXorEntry (s : Cpu) : Cpu := execute (wrapperXorArgs ++ [wrapperXorCall]) s

theorem wrapper_expand_call_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = wrapperPC base 0x36)
    (dest : canonical (expandPC base 0) = true) :
    wrapperExpandEntry s = {s with
      regs := ((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rsp)).set .rsp (s.regs.get .rsp - 8#64)
      rip := expandPC base 0
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (wrapperPC base 0x41)} := by
  have code : wrapperExpandEntry s = step wrapperExpandCall (step (move .rsi .rsp) (step (move .rdi .rbx) s)) := rfl
  rw [code, move_effect _ _ _ live, move_effect _ _ _ (by exact live), wrapperExpandCall]
  have resume : s.rip + 3#64 + 3#64 + 5#64 = wrapperPC base 0x41 := by
    rw [pc, wrapper_pc_plus, wrapper_pc_plus, wrapper_pc_plus]
  have target : wrapperPC base 0x41 + 0x49f#64 = expandPC base 0 := by
    rw [wrapperPC, expandPC, BitVec.add_assoc]
    rfl
  rw [step_call_rel _ (by exact live) (by
    change canonical (s.rip + 3#64 + 3#64 + 5#64 + 0x49f#64) = true
    rwa [resume, target])]
  simp (config := {decide := true}) only [resume, target, Regs.get_set_ne, BitVec.ofNat_eq_ofNat]

def wrapperOutputHeader (s : Cpu) : Mem :=
  (s.mem.writeSize .q (s.regs.get .r13 + 8#64) 24#64).writeSize .q (s.regs.get .r13 + 16#64) (s.regs.get .r14)

private theorem wrapper_header_offset (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .r13, disp := 8#64}) (.imm 24#64), 8⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.get .r13 + 8#64) 24#64, rip := s.rip + 8#64} := by
  simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.writeMem, Ea.addr, Ea.offset, Cpu.setRip, BitVec.add_comm]

theorem wrapper_header_effect (s : Cpu) (live : s.ms = none) :
    execute wrapperHeaderCode s = {s with mem := wrapperOutputHeader s, rip := s.rip + 12#64} := by
  simp only [execute, wrapperHeaderCode, List.foldl_cons, List.foldl_nil]
  rw [wrapper_header_offset s live, step_mov_mem_reg _ _ _ (by exact live) rfl]
  simp [wrapperOutputHeader, Cpu.getReg, Ea.addr, Ea.offset, BitVec.add_comm 16#64, BitVec.add_assoc]

private theorem wrapper_offset_add (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg .rdx) (.reg .r12), 3⟩ s = {s with
      regs := s.regs.set .rdx (s.regs.get .rdx + s.regs.get .r12)
      flags := Flags.add .q (s.regs.get .rdx) (s.regs.get .r12) s.flags
      rip := s.rip + 3#64} := by
  rw [step_add_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q, Flags.addResult]

private theorem wrapper_target_address (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rcx {base := some .r13, disp := 24#64}, 4⟩ s = {s with
      regs := s.regs.set .rcx (s.regs.get .r13 + 24#64), rip := s.rip + 4#64} := by
  rw [step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q, BitVec.add_comm 24#64]

private theorem wrapper_mode_clear (s : Cpu) (live : s.ms = none) :
    let out := step ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩ s
    out.regs = s.regs.set .r9 0#64 ∧ out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 3#64 := by
  rw [step_xor_reg_op .d .r9 false (.reg .r9) live rfl]
  simp [Cpu.getReg, Cpu.readOperand, Value.writeView, Value.trunc, BitVec.xor_self, live]

private theorem wrapper_xor_pointers_effect (s : Cpu) (live : s.ms = none) :
    let source := (s.mem.readSize .q (s.regs.get .r12 + 8#64)) + s.regs.get .r12
    execute wrapperXorPointers s = {s with
      regs := ((s.regs.set .rdi (s.regs.get .rsp)).set .rsi (s.regs.get .rbp)).set .rdx source
      flags := Flags.add .q (s.mem.readSize .q (s.regs.get .r12 + 8#64)) (s.regs.get .r12) s.flags
      rip := s.rip + 14#64} := by
  simp only [wrapperXorPointers, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rdi .rsp live]
  rw [move_effect _ .rsi .rbp (by exact live)]
  rw [load_word_effect _ .rdx .r12 8#64 5 (by exact live)]
  rw [wrapper_offset_add _ (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

private theorem wrapper_xor_tail_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute wrapperXorTailArgs s
    out.regs = ((s.regs.set .rcx (s.regs.get .r13 + 24#64)).set .r8 (s.regs.get .r14)).set .r9 0#64 ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 10#64 := by
  simp only [wrapperXorTailArgs, execute, List.foldl_cons, List.foldl_nil]
  rw [wrapper_target_address _ (by exact live)]
  rw [move_effect _ .r8 .r14 (by exact live)]
  have cleared := wrapper_mode_clear (step (move .r8 .r14) (step ⟨.lea .q .rcx {base := some .r13, disp := 24#64}, 4⟩ s))
    (by rw [wrapper_target_address _ live, move_effect _ _ _ (by exact live)]; exact live)
  rw [wrapper_target_address _ live, move_effect _ _ _ (by exact live)] at cleared
  simpa (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc] using cleared

private theorem execute_append (a b : List Instr) (s : Cpu) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
theorem wrapper_xor_args_effect (s : Cpu) (live : s.ms = none) :
    let out := execute wrapperXorArgs s
    let source := (s.mem.readSize .q (s.regs.get .r12 + 8#64)) + s.regs.get .r12
    out.regs = ((((((s.regs.set .rdi (s.regs.get .rsp)).set .rsi (s.regs.get .rbp)).set .rdx source).set
      .rcx (s.regs.get .r13 + 24#64)).set .r8 (s.regs.get .r14)).set .r9 0#64) ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 24#64 := by
  have pointers := wrapper_xor_pointers_effect s live
  have tail := wrapper_xor_tail_args_effect (execute wrapperXorPointers s) ((congrArg Cpu.ms pointers).trans live)
  rw [wrapperXorArgs, execute_append, pointers]
  rw [pointers] at tail
  simpa (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc] using tail

theorem wrapper_xor_call_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = wrapperPC base 0x4d)
    (dest : canonical (ctrXorPC base 0) = true) :
    let args := execute wrapperXorArgs s
    let out := wrapperXorEntry s
    EncryptCallEffect args out (wrapperPC base 0x6a) (ctrXorPC base 0) ∧
    (∀ r, r ≠ .rsp → out.regs.get r = args.regs.get r) := by
  let args := execute wrapperXorArgs s
  let out := wrapperXorEntry s
  obtain ⟨_, _, running, pos⟩ := wrapper_xor_args_effect s live
  have atCall : args.rip = wrapperPC base 0x65 := by rw [show args.rip = _ from pos, pc]; exact wrapper_pc_plus base 0x4d 24
  have resume : args.rip + 5#64 = wrapperPC base 0x6a := by rw [atCall]; exact wrapper_pc_plus base 0x65 5
  have target : args.rip + 5#64 + 0x5e6#64 = ctrXorPC base 0 := by
    rw [resume, wrapperPC, ctrXorPC, BitVec.add_assoc]
    rfl
  obtain ⟨cursor, stack, mem, active, kept⟩ := aes_direct_call_effect args 0x5e6#64 running (by rwa [target])
  have code : out = step wrapperXorCall args := by
    unfold out wrapperXorEntry args
    rw [execute_append]
    have call (t : Cpu) : execute [wrapperXorCall] t = step wrapperXorCall t := by simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [call]
  rw [show wrapperXorEntry s = _ from code]
  exact ⟨⟨cursor.trans target, stack, mem.trans (congrArg (fun v => args.mem.writeSize .q (args.regs.get .rsp - 8#64) v) resume), active⟩, kept⟩

private theorem wrapper_header_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (offset : DataPermitted a ⟨true, s.regs.get .r13 + 8#64, 8⟩)
    (count : DataPermitted a ⟨true, s.regs.get .r13 + 16#64, 8⟩) :
    DataGrants a wrapperHeaderCode s := by
  refine ⟨⟨[⟨true, s.regs.get .r13 + 8#64, 8⟩], ?_, ?_⟩, ⟨[⟨true, s.regs.get .r13 + 16#64, 8⟩], ?_, ?_⟩, True.intro⟩
  · simp [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, BitVec.add_comm]
  · intro e found; obtain rfl := List.mem_singleton.mp found; exact offset
  · change ctrAccesses (step _ s) _ = _
    rw [wrapper_header_offset s live]
    simp [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess, Ea.addr, Ea.offset, BitVec.add_comm]
  · intro e found; obtain rfl := List.mem_singleton.mp found; exact count

set_option maxRecDepth 8192 in
private theorem wrapper_xor_args_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (offset : DataPermitted a ⟨false, s.regs.get .r12 + 8#64, 8⟩) :
    DataGrants a wrapperXorArgs s := by
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[⟨false, s.regs.get .r12 + 8#64, 8⟩], ?_, ?_⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩
  · change ctrAccesses (step (move .rsi .rbp) (step (move .rdi .rsp) s)) (loadWord .rdx .r12 8#64 5) = _
    rw [move_effect _ _ _ live, move_effect _ _ _ (by exact live)]
    simp (config := {decide := true}) [ctrAccesses, loadWord, fromReg, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses,
      operandAccess, Ea.addr, Ea.offset, Regs.get_set_ne, BitVec.add_comm]
  · intro e found; obtain rfl := List.mem_singleton.mp found; exact offset

set_option maxRecDepth 8192 in
theorem wrapper_setup_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (offset : DataPermitted a ⟨true, s.regs.get .r13 + 8#64, 8⟩)
    (count : DataPermitted a ⟨true, s.regs.get .r13 + 16#64, 8⟩)
    (input : DataPermitted a ⟨false, s.regs.get .r12 + 8#64, 8⟩)
    (link : DataPermitted a ⟨true, s.regs.get .rsp - 8#64, 8⟩) :
    DataGrants a (wrapperHeaderCode ++ wrapperXorArgs ++ [wrapperXorCall]) s := by
  let headers := execute wrapperHeaderCode s
  let args := execute wrapperXorArgs headers
  have afterHeaders : headers = _ := wrapper_header_effect s live
  have active : headers.ms = none := congrArg Cpu.ms afterHeaders |>.trans live
  have keep (r : GPR) : headers.regs.get r = s.regs.get r := by rw [afterHeaders]
  obtain ⟨regs, _, running, _⟩ := wrapper_xor_args_effect headers active
  have sp : args.regs.get .rsp = s.regs.get .rsp := by
    rw [show args.regs = _ from regs]
    simpa (config := {decide := true}) only [Regs.get_set_ne] using keep .rsp
  rw [List.append_assoc, data_grants_append, data_grants_append]
  refine ⟨wrapper_header_data a s live offset count, wrapper_xor_args_data a headers active (by rw [keep]; exact input),
    ⟨[⟨true, s.regs.get .rsp - 8#64, 8⟩], ?_, ?_⟩, True.intro⟩
  · change ctrAccesses args wrapperXorCall = _
    simp [wrapperXorCall, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, sp]
  · intro e found; obtain rfl := List.mem_singleton.mp found; exact link

end Crypto.AES128CTR.X86_64
