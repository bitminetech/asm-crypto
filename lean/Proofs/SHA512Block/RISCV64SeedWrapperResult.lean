import Proofs.SHA512Block.RISCV64SeedWrapper

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64
open Crypto.Reference.SHA512Block (hashSeed)

private theorem wrapperEntry_output (s : CPU) :
    (seedWrapperEntered s).reg 11#5 = s.reg 11#5 := by
  have entry := (caller_enter_execution s 208).1
  have regs : (seedWrapperEntered s).regs = (s.put 2#5 (reservedStack s 208)).regs := entry
  have same : (seedWrapperEntered s).reg 11#5 = (s.put 2#5 (reservedStack s 208)).reg 11#5 := by
    unfold CPU.reg
    rw [regs]
  simpa using same

private theorem wrapperFinal_output (s : CPU) (seed : Vector UInt8 32) (inv : SeedWrapperCallInputs s seed) :
    (seedWrapperFinalEntry s).reg 11#5 = s.reg 11#5 := by
  have matched : (seedWrapperInitEntry s).reg 9#5 = (seedWrapperEntered s).reg 11#5 :=
    (seedWrapperInit_effect (seedWrapperEntered s)).2.2
  have initKeeps : (seedWrapperInitReturn s).reg 9#5 = (seedWrapperInitEntry s).reg 9#5 :=
    (seedInitCall_result _ inv.init).kept 9#5 (by decide) (by decide)
  have updateEntry : (seedWrapperUpdateEntry s).reg 9#5 = (seedWrapperInitReturn s).reg 9#5 :=
    (seedWrapperUpdate_effect (seedWrapperInitReturn s)).2.2
  have updated : (seedWrapperUpdateReturn s).reg 9#5 = (seedWrapperUpdateEntry s).reg 9#5 :=
    (seedUpdateCall_result _ inv.update inv.updateSaved).saved ⟨2, by decide⟩
  have used : (seedWrapperFinalEntry s).reg 11#5 = (seedWrapperUpdateReturn s).reg 9#5 :=
    (seedWrapperFinal_effect (seedWrapperUpdateReturn s)).2.1
  exact used.trans (updated.trans (updateEntry.trans (initKeeps.trans (matched.trans (wrapperEntry_output s)))))

theorem wrapperInner_stack (s : CPU) (seed : Vector UInt8 32) (inv : SeedWrapperCallInputs s seed) :
    (seedWrapperFinalReturn s).reg 2#5 = reservedStack s 208 := by
  have first := (seedWrapperInit_effect (seedWrapperEntered s)).1.sp
  have init := (seedInitCall_result _ inv.init).kept 2#5 (by decide) (by decide)
  have middle := (seedWrapperUpdate_effect (seedWrapperInitReturn s)).1.sp
  have update := (seedUpdateCall_result _ inv.update inv.updateSaved).stack
  have last := (seedWrapperFinal_effect (seedWrapperUpdateReturn s)).1.sp
  have final := (seedFinalizeCall_result _ seed inv.final inv.finalSaved).stack
  have regs := (caller_enter_execution s 208).1
  have sp : (seedWrapperEntered s).reg 2#5 = reservedStack s 208 := by
    unfold CPU.reg
    rw [show (seedWrapperEntered s).regs = _ from regs]
    change (s.put 2#5 (reservedStack s 208)).reg 2#5 = _
    simp
  exact final.trans (last.trans (update.trans (middle.trans (init.trans (first.trans sp)))))

private theorem wrapperMemory (s : CPU) :
    (seedWrapperReturned s).mem = (seedWrapperFinalReturn s).mem :=
  (caller_return_memory 208 (seedWrapperReturning s)).trans
    (seedFinalizeStatus_effect (seedWrapperFinalReturn s)).2.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedWrapper_digest (s : CPU) (seed : Vector UInt8 32)
    (inv : SeedWrapperCallInputs s seed) :
    (∀ i : Fin 64, (seedWrapperReturned s).mem.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val) =
      (hashSeed seed)[i.val].toBitVec) ∧
    (seedWrapperReturned s).reg 10#5 = 0#64 ∧ (seedWrapperReturned s).reg 2#5 = s.reg 2#5 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [wrapperMemory, ← wrapperFinal_output s seed inv]
    exact (seedFinalizeCall_result _ seed inv.final inv.finalSaved).result i
  · exact (callerLeave_keeps_status (seedWrapperReturning s) 208).trans (seedFinalizeStatus_effect _).1
  · have stack : (seedWrapperReturning s).reg 2#5 = reservedStack s 208 :=
      (seedFinalizeStatus_effect (seedWrapperFinalReturn s)).2.1.trans (wrapperInner_stack s seed inv)
    rw [seedWrapperReturned, caller_return_stack, stack, reservedStack, BitVec.sub_add_cancel]

end Crypto.SHA512Block.RISCV64
