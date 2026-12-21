import Proofs.KzgVerifyCellKzgProofBatch.X86Dispatch
import Proofs.HMACSHA256.X86FrameTrace

set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 8000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.ExitTrace

open X86
open Crypto.Kzg.BatchImages.X86_64 (leave record)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction restoreSlot restoreEvents
  rangeEvents releaseFrame release_step pop_step)

private theorem restore_sp (s : Cpu) (item : GPR × Nat) (fixed : item.1 ≠ .rsp) :
    (restoreSlot s item).regs.get .rsp = s.regs.get .rsp + 8#64 := by
  simp only [restoreSlot, Regs.get_set_ne _ _ _ _ fixed, Regs.get_set_same]

private theorem pop_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none)
    (fixed : ∀ item ∈ slots, item.1 ≠ .rsp) :
    rangeEvents (slots.map popInstruction ++ [⟨.ret, 1⟩]) s = restoreEvents s.rip (s.regs.get .rsp) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons item rest ih =>
    have kept := fixed item List.mem_cons_self
    have following := ih (restoreSlot s item) live (fun p h => fixed p (List.mem_cons_of_mem _ h))
    change (_, _, _) :: rangeEvents (rest.map popInstruction ++ [⟨.ret, 1⟩])
      (X86.step (popInstruction item) s) = _
    rw [pop_step _ _ live, following, restore_sp _ _ kept]
    rfl

theorem return_events (s : Cpu) (live : s.ms = none) :
    rangeEvents (leave .cell) s =
      (s.rip, ⟨.bin .add .q (.reg .rsp) (.imm 200), 7⟩, []) ::
        restoreEvents (s.rip + 7#64) (s.regs.get .rsp + 200#64) returnSlots := by
  change rangeEvents (returnCode 200#64 7) s = _
  have fixed : ∀ item ∈ returnSlots, item.1 ≠ .rsp := by
    intro item member
    simp only [returnSlots, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h <;> subst item <;> decide
  let mid := s
  let next := releaseFrame mid 200#64 7
  have later := pop_events returnSlots next live fixed
  have released : X86.step ⟨.bin .add .q (.reg .rsp) (.imm 200#64), 7⟩ mid = next :=
    release_step mid 200#64 7 live
  change (_, _, _) :: rangeEvents _ (X86.step ⟨.bin .add .q (.reg .rsp) (.imm 200#64), 7⟩ mid) = _
  rw [released]
  change _ :: rangeEvents (returnSlots.map popInstruction ++ [⟨.ret, 1⟩]) next = _
  rw [later]
  simp (config := {decide := true}) [next, releaseFrame, mid,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

#print axioms return_events
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.ExitTrace
