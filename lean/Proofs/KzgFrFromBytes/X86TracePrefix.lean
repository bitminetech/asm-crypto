import Proofs.KzgFrFromBytes.X86Fragments
import Proofs.KzgFrFromBytes.X86Tail
import Proofs.KzgFrFromDigest.X86Trace

namespace Crypto.Kzg.FrFromBytes.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (q_trunc saveEvents restoreEvents)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (DataByte Event dataAccesses)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect execute_append)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister returnSlots returnCode restoreSlot
  popInstruction pop_step releaseFrame release_step lea_stack)

open Crypto.Kzg.FrFromDigest.X86_64 (observe observe_append fromAddresses slot tailEvents observe_tail
  framed framed_pc framed_stack framed_reg framed_effect locals stack prologue decodeWord word_effect words_live
  stagedWord staged_live afterWords words_stack reverse_effect load_effect loadOperand)
open Crypto.Poly1305.X86_64 (move immediate immediate_effect execute_append loadWord)

private theorem push_effect (s : Cpu) (r : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.push .q (.reg r), len⟩ s = saveRegister s (r, len) := by
  rw [step_push_reg _ _ live]
  simp [saveRegister, Cpu.getReg, q_trunc, Size.bytes]

private theorem push_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    observe (slots.map (fun (r,n) => ⟨.push .q (.reg r), n⟩)) s =
      some (saveEvents s.rip (stack s) slots) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    obtain ⟨r,n⟩ := slot
    rw [List.map_cons, observe, push_effect _ _ _ live]
    have live' : (saveRegister s (r,n)).ms = none := live
    rw [ih _ live']
    have ptr : stack (saveRegister s (r,n)) = stack s - 8#64 := by
      simp [stack, saveRegister, Regs.get_set_same]
    rw [ptr]
    rfl

def literalOperations : List Instr :=
  decodeWord 24 0 4 4 ++ decodeWord 16 8 4 5 ++ decodeWord 8 16 4 5 ++ decodeWord 0 24 3 5

def operandEvents (pc sp src : Val) : List Event :=
  fromAddresses literalOperations pc [slot false (src + 24#64), [], slot true sp,
    slot false (src + 16#64), [], slot true (sp + 8#64),
    slot false (src + 8#64), [], slot true (sp + 16#64),
    slot false src, [], slot true (sp + 24#64)]

private theorem observe_word (s : Cpu) (source target n k : Nat) (live : s.ms = none) :
    observe (decodeWord source target n k) s = some (fromAddresses (decodeWord source target n k) s.rip
      [slot false (s.regs.get .rsi + BitVec.ofNat 64 source), [], slot true (s.regs.get .rsp + BitVec.ofNat 64 target)]) := by
  change observe [loadOperand source n, ⟨.bswap .q .rax, 3⟩, saveWord .rsp (BitVec.ofNat 64 target) .rax k] s = _
  simp only [observe, load_effect _ _ _ live, reverse_effect, live]
  simp (config := {decide := true}) [localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, Crypto.X86_64.operandAccess,
    loadOperand, saveWord, fromReg, Ea.addr, Ea.offset, fromAddresses, decodeWord, slot,
    Regs.get_set_ne, Regs.get_set_same]


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem observe_operands (s : Cpu) (live : s.ms = none) :
    observe literalOperations s = some (operandEvents s.rip (s.regs.get .rsp) (s.regs.get .rsi)) := by
  have regroup : literalOperations = decodeWord 24 0 4 4 ++ (decodeWord 16 8 4 5 ++
      (decodeWord 8 16 4 5 ++ decodeWord 0 24 3 5)) := rfl
  rw [regroup, observe_append (decodeWord 24 0 4 4), word_effect s 24 0 4 4 live, observe_word s 24 0 4 4 live]
  have liveA : (stagedWord s 24 0 4 4).ms = none := (staged_live s 24 0 4 4).trans live
  rw [observe_append (decodeWord 16 8 4 5), word_effect _ 16 8 4 5 liveA, observe_word _ 16 8 4 5 liveA]
  have liveB : (stagedWord (stagedWord s 24 0 4 4) 16 8 4 5).ms = none := (staged_live _ 16 8 4 5).trans liveA
  rw [observe_append (decodeWord 8 16 4 5), word_effect _ 8 16 4 5 liveB, observe_word _ 8 16 4 5 liveB]
  have liveC : (stagedWord (stagedWord (stagedWord s 24 0 4 4) 16 8 4 5) 8 16 4 5).ms = none :=
    (staged_live _ 8 16 4 5).trans liveB
  rw [observe_word _ 0 24 3 5 liveC]
  simp only [operandEvents, literalOperations, fromAddresses, decodeWord, List.cons_append, List.nil_append,
    stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsi), BitVec.add_zero, BitVec.add_assoc]
  rfl

private def stackAllocate : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩

def inputEvents (pc sp src : Val) : List Event :=
  saveEvents pc sp saveSlots ++ [(pc + 10#64, stackAllocate, []), (pc + 14#64, move .rbx .rdi, [])] ++
    operandEvents (pc + 17#64) (sp - 88#64) src

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem observe_input (s : Cpu) (live : s.ms = none) :
    observe loadPrefix s = some (inputEvents s.rip (s.regs.get .rsp) (s.regs.get .rsi)) := by
  have split : prologue = saveSlots.map (fun (r,n) => ⟨.push .q (.reg r), n⟩) ++ [stackAllocate] := rfl
  have pushes := Crypto.HMACSHA256.X86_64.run_save_registers saveSlots s live
  change execute (saveSlots.map (fun (r,n) => ⟨.push .q (.reg r), n⟩)) s = _ at pushes
  have headPC : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
    simp only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]; rfl
  have active : (savedDestination s).ms = none := live
  have assoc : loadPrefix = prologue ++ ([move .rbx .rdi] ++ literalOperations) := rfl
  rw [assoc, observe_append, framed_effect s live, observe_append]
  have moved : execute [move .rbx .rdi] (framed s) = savedDestination s := save_destination s live
  rw [moved, observe_operands _ active, split, observe_append, push_events _ _ live, pushes]
  have src : (savedDestination s).regs.get .rsi = s.regs.get .rsi := by
    rw [savedDestination, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsi)]
    exact framed_reg _ _ (by decide)
  have ptr : (savedDestination s).regs.get .rsp = locals s := (words_stack _).symm.trans (loaded_stack s)
  have pc : (savedDestination s).rip = s.rip + 17#64 := by
    change (framed s).rip + 3#64 = _
    rw [framed_pc, BitVec.add_assoc]; rfl
  rw [src, ptr, pc]
  change some (saveEvents s.rip (stack s) saveSlots ++ [((saveSlots.foldl saveRegister s).rip, stackAllocate, [])] ++
    [((framed s).rip, move .rbx .rdi, [])] ++ operandEvents (s.rip + 17#64) (locals s) (s.regs.get .rsi)) = _
  rw [headPC, framed_pc]
  simp only [inputEvents, locals, stack, List.append_assoc, List.cons_append, List.nil_append]

def parserTailEvents (pc sp status : Val) : List Event :=
  (pc, immediate .rax status, []) :: tailEvents (pc + 5#64) sp

theorem observe_parser_tail (s : Cpu) (status : Val) (fit : Value.trunc .d status = status) (live : s.ms = none) :
    observe (tail status) s = some (parserTailEvents s.rip (s.regs.get .rsp) status) := by
  change observe (immediate .rax status :: FrFromDigest.X86_64.afterCall) s = _
  have step : X86.step (immediate .rax status) s = reported s status := immediate_effect _ _ _ fit live
  have after := observe_tail (reported s status) live
  rw [observe, step, after]
  simp only [parserTailEvents, reported, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
  rfl

end Crypto.Kzg.FrFromBytes.X86_64
