import Proofs.AES128CTR.X86CtrRegions
import Proofs.AES128CTR.X86CtrCipherReplay

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Reference (CTRIncrement AES128Schedule)
open Crypto.ChaCha20 (atByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots returnCode)
open Crypto.Poly1305.X86_64 (callerEnter callerStack caller_enter_execution entered_caller_state DataPermitted
  pushData popData push_observations return_observations dataEvents_append data_grants_of_events readWord writeWord execute_append)

private theorem ctr_enter_data (a : Authority) (s : Cpu) (live : s.ms = none) (r : CtrXorRegions a s) :
    DataGrants a (callerEnter 72#64 4) s := by
  apply DataGrants.of_scalar (by decide +kernel)
  apply data_grants_of_events
  · rw [callerEnter, dataEvents_append, push_observations _ _ live]
    rfl
  · intro ev found
    change ev ∈ pushData saveSlots (s.regs.get .rsp) at found
    have addresses : pushData saveSlots (s.regs.get .rsp) =
        ([536, 528, 520, 512, 504, 496] : List (Fin 544)).map
          (fun i => writeWord ((ctrStackAllocation s).base + BitVec.ofNat 64 i.val)) := by
      simp [pushData, saveSlots, ctrStackAllocation, ctrXorStack, callerStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [addresses] at found
    obtain ⟨i, member, rfl⟩ := List.mem_map.mp found
    refine data_write_of_region a _ r.stackValid r.stackWrite i.val 8 ?_
    change i.val + 8 ≤ 552
    have := i.isLt
    omega

private theorem ctr_leave_data (a : Authority) (s ready : Cpu) (live : ready.ms = none)
    (sp : ready.regs.get .rsp = ctrXorStack s) (r : CtrXorRegions a s) :
    DataGrants a (returnCode 72#64 4) ready := by
  apply DataGrants.of_scalar (by decide +kernel)
  apply data_grants_of_events (return_observations _ _ _ live)
  intro ev found
  have addresses : popData returnSlots (ready.regs.get .rsp + 72#64) =
      ([496, 504, 512, 520, 528, 536, 544] : List (Fin 545)).map
        (fun i => readWord ((ctrStackAllocation s).base + BitVec.ofNat 64 i.val)) := by
    simp [sp, popData, returnSlots, ctrStackAllocation, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [addresses] at found
  obtain ⟨i, member, rfl⟩ := List.mem_map.mp found
  refine data_read_of_region a _ r.stackValid r.stackRead i.val 8 ?_
  change i.val + 8 ≤ 552
  have := i.isLt
  omega

set_option maxRecDepth 8192 in
private theorem ctr_setup_data (a : Authority) (s : Cpu) (live : s.ms = none) (r : CtrXorRegions a s) :
    DataGrants a ctrXorSetupCode s := by
  let opened := ctrXorEnter s
  let ready := ctrXorPrepared s
  have entered : opened = _ := caller_enter_execution s 72#64 4 live
  obtain ⟨status, _, regs, _⟩ := entered_caller_state s 72#64 4
  have active : opened.ms = none := (congrArg Cpu.ms entered).trans (status.trans live)
  have sp : opened.regs.get .rsp = ctrXorStack s := by rw [entered, regs, Regs.get_set_same]; rfl
  have marker : ctrModeAddress opened = (ctrStackAllocation s).base + BitVec.ofNat 64 488 := by
    rw [ctrModeAddress, sp]
    simp [ctrStackAllocation, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have stageGrant : DataPermitted a ⟨true, ctrModeAddress opened, 8⟩ := by
    rw [marker]
    exact data_write_of_region a _ r.stackValid r.stackWrite 488 8 (by change 488 + 8 ≤ 552; decide)
  obtain ⟨moved, _, _, running⟩ := ctr_xor_arguments_effect opened active
  have counter : ready.regs.get .rsi = s.regs.get .rsi := by
    rw [show ready.regs = _ from moved, entered, regs]
    simp (config := {decide := true}) only [Regs.get_set_ne]
  have counterGrants : DataGrants a loadCounterCode ready := load_counter_data a ready running
    (by rw [counter]
        simpa only [ctrCounterRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          data_read_of_region a _ r.counterValid r.counterRead 0 8 (by change 0 + 8 ≤ 16; decide))
    (by rw [counter]
        exact data_read_of_region a _ r.counterValid r.counterRead 8 8 (by change 8 + 8 ≤ 16; decide))
  unfold ctrXorSetupCode
  rw [data_grants_append, data_grants_append, execute_append]
  exact ⟨⟨ctr_enter_data a s live r, ctr_xor_arguments_data a opened active stageGrant⟩, counterGrants⟩

attribute [local irreducible] ctrXorStart runCtrBatches ctrXorBeforeReturn

set_option maxRecDepth 8192 in
theorem ctr_xor_access_of_regions (base : Val) (a : Authority) (s : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0) (modeArg : s.regs.get .r9 = ctrModeWord mode)
    (access : CtrXorLeafAccess base s mode schedule) (r : CtrXorRegions a s) :
    CtrXorReplayAccess base a s mode schedule := by
  let start := ctrXorStart s
  let n := ctrBatches start
  let finished := runCtrBatches start mode n
  let returned := ctrXorBody s mode
  have initialized := ctr_xor_entry_effect base s live pc access.counter
  have marker := initialized.mode.trans modeArg
  have phase := ctr_batches_effect base start mode n initialized.live initialized.pc marker access.iterations.iteration
  obtain ⟨regs, _, _, running, _⟩ :=
    ctr_loop_exhausted base start mode initialized.live initialized.pc marker access.iterations.iteration access.exit
  have returning : returned.ms = none := by simpa only [returned, ctrXorBody, start] using running
  have stack : returned.regs.get .rsp = ctrXorStack s := by
    change (ctrXorBeforeReturn start mode).regs.get .rsp = _
    rw [show (ctrXorBeforeReturn start mode).regs = finished.regs from regs]
    exact phase.stack.trans initialized.stack
  exact ⟨access, ctr_setup_data a s live r,
    fun i h => (ctr_batches_regions base a s mode schedule live pc modeArg access r i h).1,
    ctr_leave_data a s returned returning stack r⟩

end Crypto.AES128CTR.X86_64
