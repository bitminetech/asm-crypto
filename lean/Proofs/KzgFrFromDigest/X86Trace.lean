import Proofs.KzgFrFromDigest.X86Fragments
import Proofs.KzgFrFromDigest.X86Return
import Proofs.KzgFrFromDigest.X86Observations

namespace Crypto.Kzg.FrFromDigest.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (q_trunc saveEvents restoreEvents)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (DataByte Event dataAccesses)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect execute_append)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister returnSlots returnCode restoreSlot
  popInstruction pop_step releaseFrame release_step lea_stack)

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

private def operandEvents (pc sp src : Val) : List Event :=
  fromAddresses prepareOperands pc [slot false (src + 24#64), [], slot true sp,
    slot false (src + 16#64), [], slot true (sp + 8#64),
    slot false (src + 8#64), [], slot true (sp + 16#64),
    slot false src, [], slot true (sp + 24#64), [], [], []]

private theorem observe_word (s : Cpu) (source target n k : Nat) (live : s.ms = none) :
    observe (decodeWord source target n k .rdi) s = some (fromAddresses (decodeWord source target n k .rdi) s.rip
      [slot false (s.regs.get .rdi + BitVec.ofNat 64 source), [], slot true (s.regs.get .rsp + BitVec.ofNat 64 target)]) := by
  change observe [loadOperand source n .rdi, ⟨.bswap .q .rax, 3⟩, saveWord .rsp (BitVec.ofNat 64 target) .rax k] s = _
  simp only [observe, load_effect _ _ _ live .rdi, reverse_effect, live]
  simp (config := {decide := true}) [localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, dataAccesses, Crypto.X86_64.operandAccess,
    loadOperand, saveWord, fromReg, Ea.addr, Ea.offset, fromAddresses, decodeWord, slot,
    Regs.get_set_ne, Regs.get_set_same]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem observe_operands (s : Cpu) (live : s.ms = none) :
    observe prepareOperands s = some (operandEvents s.rip (s.regs.get .rsp) (s.regs.get .rdi)) := by
  change observe (decodeWord 24 0 4 4 .rdi ++ (decodeWord 16 8 4 5 .rdi ++ (decodeWord 8 16 4 5 .rdi ++
    (decodeWord 0 24 3 5 .rdi ++ [moveDestination, ⟨.lea .q .rdi (fromReg .rsp), 4⟩, poolAddress])))) s = _
  rw [observe_append (decodeWord 24 0 4 4 .rdi), word_effect s 24 0 4 4 live .rdi, observe_word s 24 0 4 4 live]
  have liveA : (stagedWord s 24 0 4 4 .rdi).ms = none := (staged_live s 24 0 4 4 .rdi).trans live
  rw [observe_append (decodeWord 16 8 4 5 .rdi), word_effect _ 16 8 4 5 liveA .rdi, observe_word _ 16 8 4 5 liveA]
  have liveB : (stagedWord (stagedWord s 24 0 4 4 .rdi) 16 8 4 5 .rdi).ms = none := (staged_live _ 16 8 4 5 .rdi).trans liveA
  rw [observe_append (decodeWord 8 16 4 5 .rdi), word_effect _ 8 16 4 5 liveB .rdi, observe_word _ 8 16 4 5 liveB]
  have liveC : (stagedWord (stagedWord (stagedWord s 24 0 4 4 .rdi) 16 8 4 5 .rdi) 8 16 4 5 .rdi).ms = none :=
    (staged_live _ 8 16 4 5 .rdi).trans liveB
  rw [observe_append (decodeWord 0 24 3 5 .rdi), word_effect _ 0 24 3 5 liveC .rdi, observe_word _ 0 24 3 5 liveC]
  change _ = some (operandEvents s.rip (s.regs.get .rsp) (s.regs.get .rdi))
  have active : (afterWords s).ms = none := (words_live s).trans live
  have tail : observe [moveDestination, ⟨.lea .q .rdi (fromReg .rsp), 4⟩, poolAddress] (afterWords s) =
      some [((afterWords s).rip, moveDestination, []),
        ((afterWords s).rip + 3#64, ⟨.lea .q .rdi (fromReg .rsp), 4⟩, []),
        ((afterWords s).rip + 7#64, poolAddress, [])] := by
    change observe [moveDestination, ⟨.lea .q .rdi {base := some .rsp, disp := 0#64}, 4⟩, poolAddress] _ = _
    simp only [observe, destination_effect, lea_stack, active, BitVec.add_assoc]
    unfold moveDestination
    rfl
  rw [show stagedWord (stagedWord (stagedWord (stagedWord s 24 0 4 4 .rdi) 16 8 4 5 .rdi) 8 16 4 5 .rdi) 0 24 3 5 .rdi =
    afterWords s from rfl, tail]
  simp only [operandEvents, prepareOperands, fromAddresses, decodeWord, List.cons_append, List.nil_append,
    words_pc, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdi), BitVec.add_zero, BitVec.add_assoc]
  rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem observe_entry (s : Cpu) (live : s.ms = none) :
    observe beforeCall s = some (entryEvents s.rip (s.regs.get .rsp) (s.regs.get .rdi)) := by
  have split : prologue = saveSlots.map (fun (r,n) => ⟨.push .q (.reg r), n⟩) ++ [stackAllocate] := rfl
  have pushes := Crypto.HMACSHA256.X86_64.run_save_registers saveSlots s live
  change execute (saveSlots.map (fun (r,n) => ⟨.push .q (.reg r), n⟩)) s = _ at pushes
  have prefixPC : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
    simp only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
    rfl
  have active : (framed s).ms = none := live
  rw [beforeCall, observe_append, framed_effect s live, observe_operands _ active, framed_pc, framed_stack, framed_reg s .rdi (by decide),
    split, observe_append, push_events _ _ live, pushes]
  change some (saveEvents s.rip (stack s) saveSlots ++ [((saveSlots.foldl saveRegister s).rip, stackAllocate, [])] ++
    operandEvents (s.rip + 14#64) (locals s) (s.regs.get .rdi)) = _
  rw [prefixPC]
  simp only [entryEvents, beforeCall, prologue, saveSlots, fromAddresses, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, operandEvents, decodeWord, saveEvents, locals, stack, BitVec.sub_sub, BitVec.add_assoc]
  congr <;> bv_omega

end Crypto.Kzg.FrFromDigest.X86_64
