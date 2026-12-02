import Proofs.AES128CTR.X86EncryptPrepare
import Proofs.AES128CTR.KeySchedule
import Proofs.AES128CTR.X86Fragments

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (returnCode pushedMemory savedBase)
open Crypto.Poly1305.X86_64 (callerEnter callerStack caller_enter_execution entered_caller_state
  DataPermitted loadWord load_word_effect move move_effect immediate_effect)

def expandPC (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 (expandOffset + offset)
def roundConstantOffset : Nat := expandOffset + 0x34 + 0x13fc

def expandMoveArgs : List Instr := [move .rbx .rdi, move .rbp .rsi]

def expandStoreWord (offset : Val) (width : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsp, disp := offset}) (.reg .rax), width⟩

def copyExpandWord (offset : Val) (loadWidth storeWidth : Nat) : List Instr :=
  [loadWord .rax .rbx offset loadWidth, expandStoreWord offset storeWidth]

def expandIndex : Instr := ⟨.mov .d (.reg .r12) (.imm 4#64), 6⟩
def expandRoundConstant : Instr := ⟨.lea .q .r13 {ripRel := true, disp := 0x13fc#64}, 7⟩

def expandSetup : List Instr :=
  expandMoveArgs ++ copyExpandWord 0#64 3 4 ++ copyExpandWord 8#64 4 5 ++ [expandIndex, expandRoundConstant]

set_option maxRecDepth 8192 in
theorem expand_entry_code_bound :
    (expandInstructions.take 7).mapM decodeChunk = some (callerEnter 248#64 7) ∧
    ((expandInstructions.drop 7).take 8).mapM decodeChunk = some expandSetup ∧
    (expandInstructions.drop 66).mapM decodeChunk = some (returnCode 248#64 7) := by
  decide +kernel

theorem expand_round_constants_bound (i : Fin 10) :
    literals[roundConstantOffset - literalsOffset + i.val]?.map UInt8.toBitVec =
      some ((Nat.repeat EthLib.Cryptography.Aes.xtimes i.val 1).toBitVec) := by
  fin_cases i <;> decide +kernel

private theorem expand_store_word (s : Cpu) (offset : Val) (width : Nat) (live : s.ms = none) :
    step (expandStoreWord offset width) s =
      {s with
        mem := s.mem.writeSize .q (s.regs.get .rsp + offset) (s.regs.get .rax)
        rip := s.rip + BitVec.ofNat 64 width} := by
  rw [expandStoreWord, step_mov_mem_reg _ _ _ live rfl]
  simp [Cpu.getReg, Ea.addr, Ea.offset, Value.trunc_q, BitVec.add_comm]

private theorem expand_copy_effect (s : Cpu) (offset : Val) (loadWidth storeWidth : Nat) (live : s.ms = none) :
    let word := s.mem.readSize .q (s.regs.get .rbx + offset)
    execute (copyExpandWord offset loadWidth storeWidth) s =
      {s with
        regs := s.regs.set .rax word
        mem := s.mem.writeSize .q (s.regs.get .rsp + offset) word
        rip := s.rip + BitVec.ofNat 64 (loadWidth + storeWidth)} := by
  simp only [copyExpandWord, execute, List.foldl_cons, List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live, expand_store_word _ _ _ (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, BitVec.ofNat_add, BitVec.add_assoc]

private theorem expand_arguments_effect (s : Cpu) (live : s.ms = none) :
    execute expandMoveArgs s = {s with
      regs := (s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)
      rip := s.rip + 6#64} := by
  simp only [expandMoveArgs, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ _ _ live, move_effect _ _ _ (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_assoc]

private theorem expand_index_effect (s : Cpu) (live : s.ms = none) :
    step expandIndex s = {s with regs := s.regs.set .r12 4#64, rip := s.rip + 6#64} := by
  rw [expandIndex, step_mov_reg_imm _ _ _ live]
  change {s with regs := s.regs.set .r12 (Value.writeView .d (s.regs.get .r12) 4#64), rip := _} = _
  simp [Value.writeView, Value.trunc, Size.mask]

private theorem expand_rcon_effect (s : Cpu) (live : s.ms = none) :
    step expandRoundConstant s = {s with
      regs := s.regs.set .r13 (s.rip + (7#64 + 0x13fc#64)), rip := s.rip + 7#64} := by
  rw [expandRoundConstant, step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q, BitVec.add_assoc]

def expandPrepare (s : Cpu) : Cpu := execute expandSetup (execute (callerEnter 248#64 7) s)

def expandStack (s : Cpu) : Val := callerStack s 248#64

private theorem execute_append (a b : List Instr) (s : Cpu) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

private theorem expand_setup_effect (s : Cpu) (live : s.ms = none) :
    let out := execute expandSetup s
    let m := s.mem.writeSize .q (s.regs.get .rsp) (s.mem.readSize .q (s.regs.get .rdi))
    let hi := m.readSize .q (s.regs.get .rdi + 8#64)
    out.regs.get .rbx = s.regs.get .rdi ∧ out.regs.get .rbp = s.regs.get .rsi ∧
    out.regs.get .r12 = 4#64 ∧ out.regs.get .r13 = s.rip + (35#64 + 0x13fc#64) ∧
    out.regs.get .rsp = s.regs.get .rsp ∧ out.mem = m.writeSize .q (s.regs.get .rsp + 8#64) hi ∧
    out.rip = s.rip + 35#64 ∧ out.ms = none := by
  dsimp only
  simp only [expandSetup, execute_append]
  have endCode (t : Cpu) (alive : t.ms = none) :
      execute [expandIndex, expandRoundConstant] t =
        {t with
          regs := (t.regs.set .r12 4#64).set .r13 (t.rip + (13#64 + 0x13fc#64))
          rip := t.rip + 13#64} := by
    simp only [execute, List.foldl_cons, List.foldl_nil, expand_index_effect t alive]
    rw [expand_rcon_effect _ (by exact alive)]
    simp [BitVec.add_assoc]
  rw [expand_arguments_effect _ live, expand_copy_effect _ 0#64 3 4 (by exact live),
    expand_copy_effect _ 8#64 4 5 (by exact live), endCode _ (by exact live)]
  simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same,
    show BitVec.ofNat 64 (3 + 4) = 7#64 from rfl, show BitVec.ofNat 64 (4 + 5) = 9#64 from rfl,
    BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, live, true_and]

theorem expand_prepare_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = expandPC base 0) :
    let out := expandPrepare s
    let saved := pushedMemory s 6
    let copied := saved.writeSize .q (expandStack s) (saved.readSize .q (s.regs.get .rdi))
    out.regs.get .rbx = s.regs.get .rdi ∧ out.regs.get .rbp = s.regs.get .rsi ∧
    out.regs.get .r12 = 4#64 ∧ out.regs.get .r13 = base + BitVec.ofNat 64 roundConstantOffset ∧
    out.regs.get .rsp = expandStack s ∧
    out.mem = copied.writeSize .q (expandStack s + 8#64) (copied.readSize .q (s.regs.get .rdi + 8#64)) ∧
    out.rip = expandPC base 0x34 ∧ out.ms = none := by
  let entered := execute (callerEnter 248#64 7) s
  have formula : entered = _ := caller_enter_execution s 248#64 7 live
  obtain ⟨status, position, regs, memory⟩ := entered_caller_state s 248#64 7
  have entryLive : entered.ms = none := (congrArg Cpu.ms formula).trans (status.trans live)
  have entryPC : entered.rip = s.rip + 17#64 := (congrArg Cpu.rip formula).trans position
  have entryMem : entered.mem = pushedMemory s 6 := (congrArg Cpu.mem formula).trans memory
  have entryRegs : entered.regs = s.regs.set .rsp (expandStack s) := (congrArg Cpu.regs formula).trans regs
  obtain ⟨key, schedule, count, constants, sp, mem, cursor, active⟩ := expand_setup_effect entered entryLive
  dsimp only [expandPrepare]
  refine ⟨?_, ?_, count, ?_, ?_, ?_, ?_, active⟩
  · rw [key, entryRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdi)]
  · rw [schedule, entryRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rsi)]
  · rw [constants, entryPC, pc, expandPC, roundConstantOffset, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [sp, entryRegs, Regs.get_set_same]
  · rw [mem, entryMem, entryRegs, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdi)]
  · rw [cursor, entryPC, pc, expandPC, expandPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl

private theorem expand_copy_data (a : Authority) (s : Cpu) (offset : Val) (loadWidth storeWidth : Nat)
    (live : s.ms = none) (read : DataPermitted a ⟨false, s.regs.get .rbx + offset, 8⟩)
    (write : DataPermitted a ⟨true, s.regs.get .rsp + offset, 8⟩) :
    DataGrants a (copyExpandWord offset loadWidth storeWidth) s := by
  refine ⟨⟨[⟨false, s.regs.get .rbx + offset, 8⟩], ?_, ?_⟩,
    ⟨[⟨true, s.regs.get .rsp + offset, 8⟩], ?_, ?_⟩, True.intro⟩
  · simp [ctrAccesses, loadWord, fromReg, Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, operandAccess,
      Ea.addr, Ea.offset, BitVec.add_comm]
  · intro event mem
    obtain rfl := List.mem_singleton.mp mem
    exact read
  · change ctrAccesses (step (loadWord .rax .rbx offset loadWidth) s) (expandStoreWord offset storeWidth) = _
    rw [load_word_effect _ _ _ _ _ live]
    simp (config := {decide := true}) [ctrAccesses, expandStoreWord, Crypto.HMACSHA256.X86_64.localAccesses,
      dataAccesses, operandAccess, Ea.addr, Ea.offset, Regs.get_set_ne, BitVec.add_comm]
  · intro event mem
    obtain rfl := List.mem_singleton.mp mem
    exact write

set_option maxRecDepth 8192 in
theorem expand_setup_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (read : ∀ offset : Bool, DataPermitted a ⟨false, s.regs.get .rdi + (if offset then 8#64 else 0#64), 8⟩)
    (write : ∀ offset : Bool, DataPermitted a ⟨true, s.regs.get .rsp + (if offset then 8#64 else 0#64), 8⟩) :
    DataGrants a expandSetup s := by
  let args := execute expandMoveArgs s
  let copied := execute (copyExpandWord 0#64 3 4) args
  have shape : args = _ := expand_arguments_effect s live
  have active : args.ms = none := (congrArg Cpu.ms shape).trans live
  have first : copied = _ := expand_copy_effect args 0#64 3 4 active
  have running : copied.ms = none := (congrArg Cpu.ms first).trans active
  have optArg : args.regs.get .rbx = s.regs.get .rdi := by
    rw [shape, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ .rbx), Regs.get_set_same]
  have argStack : args.regs.get .rsp = s.regs.get .rsp := by
    rw [shape]
    simp (config := {decide := true}) only [Regs.get_set_ne]
  have kept (r : GPR) (different : r ≠ .rax) : copied.regs.get r = args.regs.get r := by
    rw [first, Regs.get_set_ne _ _ _ _ different.symm]
  unfold expandSetup
  simp only [List.append_assoc, data_grants_append]
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩,
    expand_copy_data a args 0#64 3 4 active (by rw [optArg]; exact read false) (by rw [argStack]; exact write false),
    expand_copy_data a copied 8#64 4 5 running (by rw [kept .rbx (by decide), optArg]; exact read true)
      (by rw [kept .rsp (by decide), argStack]; exact write true),
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩⟩

end Crypto.AES128CTR.X86_64
