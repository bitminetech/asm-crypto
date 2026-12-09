import Proofs.BlsFpFromBytes.X86ADXStandardFragments
import Proofs.BlsFpFromBytes.X86ADXStandardTail
import Proofs.KzgFrFromDigest.X86Trace
import Proofs.BlsFpCanonical.X86Trace

namespace Crypto.BlsFpFromBytes.StandardADXX86_64

open X86 Crypto.Baseline
open Crypto.BlsFpFromBytes.StandardAccelerated
open Crypto.HMACSHA256.X86_64 (q_trunc saveEvents restoreEvents)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (DataByte Event dataAccesses)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect execute_append)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister returnSlots returnCode restoreSlot
  popInstruction pop_step releaseFrame release_step lea_stack)

open Crypto.Kzg.FrFromDigest.X86_64 (observe observe_append fromAddresses slot decodeWord word_effect
  reverse_effect)
open Crypto.BlsFpCanonical.X86_64 (framed framed_pc framed_stack framed_reg framed_effect locals stack suffixEvents tail_events)
open Crypto.Kzg.FrCanonical.X86_64 (observations)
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
  decodeWord 40 0 4 4 ++ decodeWord 32 8 4 5 ++ decodeWord 24 16 4 5 ++ decodeWord 16 24 4 5 ++ decodeWord 8 32 4 5 ++ decodeWord 0 40 3 5

def operandEvents (pc sp src : Val) : List Event :=
  fromAddresses literalOperations pc [
    slot false (src + 40#64), [], slot true sp,
    slot false (src + 32#64), [], slot true (sp + 8#64),
    slot false (src + 24#64), [], slot true (sp + 16#64),
    slot false (src + 16#64), [], slot true (sp + 24#64),
    slot false (src + 8#64), [], slot true (sp + 32#64),
    slot false src, [], slot true (sp + 40#64)]

private theorem observe_word (s : Cpu) (source target n k : Nat) (live : s.ms = none) :
    observe (decodeWord source target n k) s = some (fromAddresses (decodeWord source target n k) s.rip
      [slot false (s.regs.get .rdi + BitVec.ofNat 64 source), [], slot true (s.regs.get .rsp + BitVec.ofNat 64 target)]) := by
  change observe [loadOperand source n, ⟨.bswap .q .rax, 3⟩, saveWord .rsp (BitVec.ofNat 64 target) .rax k] s = _
  simp only [observe, load_effect _ _ _ live, reverse_effect, live]
  simp (config := {decide := true}) [localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, Crypto.X86_64.operandAccess,
    loadOperand, saveWord, fromReg, Ea.addr, Ea.offset, fromAddresses, decodeWord, slot,
    Regs.get_set_ne, Regs.get_set_same]


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem observe_operands (s : Cpu) (live : s.ms = none) :
    observe literalOperations s = some (operandEvents s.rip (s.regs.get .rsp) (s.regs.get .rdi)) := by
  have regroup : literalOperations = decodeWord 40 0 4 4 ++ (decodeWord 32 8 4 5 ++ (decodeWord 24 16 4 5 ++ (decodeWord 16 24 4 5 ++ (decodeWord 8 32 4 5 ++ (decodeWord 0 40 3 5))))) := rfl
  rw [regroup]
  rw [observe_append (decodeWord 40 0 4 4), word_effect _ 40 0 4 4 live, observe_word _ 40 0 4 4 live]
  have live0 : (stagedWord s 40 0 4 4).ms = none := (staged_live _ 40 0 4 4).trans live
  rw [observe_append (decodeWord 32 8 4 5), word_effect _ 32 8 4 5 live0, observe_word _ 32 8 4 5 live0]
  have live1 : (stagedWord (stagedWord s 40 0 4 4) 32 8 4 5).ms = none := (staged_live _ 32 8 4 5).trans live0
  rw [observe_append (decodeWord 24 16 4 5), word_effect _ 24 16 4 5 live1, observe_word _ 24 16 4 5 live1]
  have live2 : (stagedWord (stagedWord (stagedWord s 40 0 4 4) 32 8 4 5) 24 16 4 5).ms = none := (staged_live _ 24 16 4 5).trans live1
  rw [observe_append (decodeWord 16 24 4 5), word_effect _ 16 24 4 5 live2, observe_word _ 16 24 4 5 live2]
  have live3 : (stagedWord (stagedWord (stagedWord (stagedWord s 40 0 4 4) 32 8 4 5) 24 16 4 5) 16 24 4 5).ms = none := (staged_live _ 16 24 4 5).trans live2
  rw [observe_append (decodeWord 8 32 4 5), word_effect _ 8 32 4 5 live3, observe_word _ 8 32 4 5 live3]
  have live4 : (stagedWord (stagedWord (stagedWord (stagedWord (stagedWord s 40 0 4 4) 32 8 4 5) 24 16 4 5) 16 24 4 5) 8 32 4 5).ms = none := (staged_live _ 8 32 4 5).trans live3
  rw [observe_word _ 0 40 3 5 live4]
  simp only [operandEvents, literalOperations, fromAddresses, decodeWord, List.cons_append, List.nil_append,
    stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdi), BitVec.add_zero, BitVec.add_assoc]
  rfl

private def stackAllocate : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩

def inputEvents (pc sp src : Val) : List Event :=
  saveEvents pc sp saveSlots ++ [(pc + 10#64, stackAllocate, []), (pc + 14#64, move .rbx .rsi, [])] ++
    operandEvents (pc + 17#64) (sp - 104#64) src

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem observe_input (s : Cpu) (live : s.ms = none) :
    observe loadPrefix s = some (inputEvents s.rip (s.regs.get .rsp) (s.regs.get .rdi)) := by
  have split : prologue = saveSlots.map (fun (r,n) => ⟨.push .q (.reg r), n⟩) ++ [stackAllocate] := rfl
  have pushes := Crypto.HMACSHA256.X86_64.run_save_registers saveSlots s live
  change execute (saveSlots.map (fun (r,n) => ⟨.push .q (.reg r), n⟩)) s = _ at pushes
  have headPC : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
    simp only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]; rfl
  have active : (savedDestination s).ms = none := live
  have assoc : loadPrefix = prologue ++ ([move .rbx .rsi] ++ literalOperations) := rfl
  have entry : execute prologue s = framed s := framed_effect s live
  rw [assoc, observe_append, entry, observe_append]
  have moved : execute [move .rbx .rsi] (framed s) = savedDestination s := save_destination s live
  rw [moved, observe_operands _ active, split, observe_append, push_events _ _ live, pushes]
  have src : (savedDestination s).regs.get .rdi = s.regs.get .rdi := by
    rw [savedDestination, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rdi)]
    exact framed_reg _ _ (by decide)
  have ptr : (savedDestination s).regs.get .rsp = locals s := (words_stack _).symm.trans (loaded_stack s)
  have pc : (savedDestination s).rip = s.rip + 17#64 := by
    change (framed s).rip + 3#64 = _
    rw [framed_pc, BitVec.add_assoc]; rfl
  rw [src, ptr, pc]
  change some (saveEvents s.rip (stack s) saveSlots ++ [((saveSlots.foldl saveRegister s).rip, stackAllocate, [])] ++
    [((framed s).rip, move .rbx .rsi, [])] ++ operandEvents (s.rip + 17#64) (locals s) (s.regs.get .rdi)) = _
  rw [headPC, framed_pc]
  simp only [inputEvents, locals, stack, List.append_assoc, List.cons_append, List.nil_append]

def parserTailEvents (pc sp status : Val) : List Event :=
  (pc, immediate .rax status, []) :: suffixEvents (pc + 5#64) sp

theorem tail_observations (s : Cpu) (status : Val) (fit : Value.trunc .d status = status) (live : s.ms = none) :
    observations (tail status) s = parserTailEvents s.rip (s.regs.get .rsp) status := by
  change observations (immediate .rax status :: Crypto.BlsFpCanonical.X86_64.afterCall) s = _
  have effect : X86.step (immediate .rax status) s = reported s status := immediate_effect _ _ _ fit live
  have active : (reported s status).ms = none := live
  rw [observations, effect, tail_events _ active]
  simp only [parserTailEvents, reported, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
  rfl

end Crypto.BlsFpFromBytes.StandardADXX86_64
