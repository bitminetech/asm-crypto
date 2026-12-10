import Proofs.BlsFpCanonical.X86StandardReturn
import Proofs.HMACSHA256.X86FrameTrace

namespace Crypto.BlsFpCanonical.X86_64.StandardCall

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.X86_64 (Event)
open Crypto.Kzg.FrCanonical.X86_64 (observations observations_append)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots saveRegister saveEvents restoreEvents popInstruction pop_step
  restoreSlot releaseFrame release_step returnCode)

def stackAllocate : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩
def stackRelease : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩

private theorem push_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    observations (slots.map Crypto.Kzg.FrMul.X86_64.pushInstruction) s =
      saveEvents s.rip (stack s) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    obtain ⟨r,n⟩ := slot
    rw [List.map_cons, observations, Crypto.Kzg.FrMul.X86_64.call_push_step _ _ live]
    have live' : (saveRegister s (r,n)).ms = none := live
    rw [ih _ live']
    have atStack : (saveRegister s (r,n)).regs.get .rsp = stack s - 8#64 := by
      change (s.regs.set .rsp (s.regs.get .rsp - 8#64)).get .rsp = s.regs.get .rsp - 8#64
      exact Regs.get_set_same s.regs .rsp _
    have atPC : (saveRegister s (r,n)).rip = s.rip + BitVec.ofNat 64 n := rfl
    change _ :: saveEvents (saveRegister s (r,n)).rip ((saveRegister s (r,n)).regs.get .rsp) tail = _
    rw [atStack, atPC]
    rfl

def prefixEvents (pc sp : Val) : List Event :=
  saveEvents pc sp saveSlots ++ [(pc + 10#64, stackAllocate, [])] ++
    literalEvents (pc + 14#64) (sp - 104#64)

private theorem pushed_live (slots : List (GPR × Nat)) (s : Cpu) :
    (slots.foldl saveRegister s).ms = s.ms := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih => exact ih (saveRegister s slot)

private theorem frame_live (s : Cpu) : (framed s).ms = s.ms := by
  change (saveSlots.foldl saveRegister s).ms = s.ms
  exact pushed_live _ _

attribute [local irreducible] framed

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem prefix_events (s : Cpu) (live : s.ms = none) :
    observations beforeCall s = prefixEvents s.rip (stack s) := by
  have split : prologue = saveSlots.map Crypto.Kzg.FrMul.X86_64.pushInstruction ++ [stackAllocate] := rfl
  have pushes := Crypto.HMACSHA256.X86_64.run_save_registers saveSlots s live
  change execute (saveSlots.map Crypto.Kzg.FrMul.X86_64.pushInstruction) s = _ at pushes
  have prefixPC : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
    simp only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
    rfl
  have active := (frame_live s).trans live
  rw [beforeCall, observations_append, framed_effect s live,
    split, observations_append, push_events _ _ live, pushes, literal_events _ active,
    framed_pc, framed_stack]
  change saveEvents s.rip (stack s) saveSlots ++ [((saveSlots.foldl saveRegister s).rip, stackAllocate, [])] ++
    literalEvents (s.rip + 14#64) (locals s) = _
  rw [prefixPC]
  rfl

private theorem pop_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none)
    (safe : ∀ slot ∈ slots, slot.1 ≠ .rsp) :
    observations (slots.map popInstruction ++ [⟨.ret, 1⟩]) s = restoreEvents s.rip (stack s) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    rw [List.map_cons, List.cons_append, observations, pop_step _ _ live]
    have running : (restoreSlot s slot).ms = none := live
    rw [ih _ running (fun p h => safe p (List.mem_cons_of_mem _ h))]
    have ptr : stack (restoreSlot s slot) = stack s + 8#64 := by
      unfold stack restoreSlot
      rw [Regs.get_set_ne _ _ _ _ (safe _ List.mem_cons_self), Regs.get_set_same]
    rw [ptr]
    rfl

def suffixEvents (pc sp : Val) : List Event :=
  (pc, stackRelease, []) :: restoreEvents (pc + 4#64) (sp + 56#64) returnSlots

theorem tail_events (s : Cpu) (live : s.ms = none) :
    observations afterCall s = suffixEvents s.rip (stack s) := by
  change observations (stackRelease :: (returnSlots.map popInstruction ++ [⟨.ret, 1⟩])) s = _
  rw [observations, show step stackRelease s = releaseFrame s 56#64 4 from release_step _ _ _ live]
  have active : (releaseFrame s 56#64 4).ms = none := live
  rw [pop_events _ _ active (by decide +kernel)]
  have ptr : stack (releaseFrame s 56#64 4) = stack s + 56#64 :=
    Regs.get_set_same s.regs .rsp (s.regs.get .rsp + 56#64)
  rw [ptr]
  rfl

end Crypto.BlsFpCanonical.X86_64.StandardCall
