import Proofs.HKDFSHA256.ARM64ExpandBlock
import Proofs.HKDFSHA256.ARM64ExpandTraceFragments

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference
open Crypto.HMACSHA256.ARM64 (Addr rangeEvents range_agree_on)

set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

private theorem address_trace {a b u v : Arm64.State} {iteration : Nat} {xs ys : List InstructionObservation}
    (left : AddressObservations a u iteration xs) (right : AddressObservations b v iteration ys)
    (pc : a.pc = b.pc) (sp : a.sp = b.sp)
    (liveA : a.status = .Running) (liveB : b.status = .Running)
    (scratch : a.readReg64 .x21 = b.readReg64 .x21) :
    xs = ys := by
  cases left with
  | first zero _ eqA =>
    cases right with
    | later more => exact (more zero).elim
    | first _ _ eqB =>
      have setup := (range_agree_on (before := []) (after := []) (by decide +kernel)
        (expand_first_pad_arguments a) (expand_first_pad_arguments b) liveA liveB pc sp (by simp [RegistersAgree])).1
      have key := (range_agree_on (before := []) (after := []) (by decide +kernel)
        (expand_pad_key_pointer (firstPadArguments a)) (expand_pad_key_pointer (firstPadArguments b))
        liveA liveB (congrArg (· + 44#64) pc) sp (by simp [RegistersAgree])).1
      rw [eqA, eqB, setup, key]
  | later more savedA frontA backA savedAEffect effA obsA =>
    cases right with
    | first zero => exact (more zero).elim
    | later _ savedB frontB backB savedBEffect effB obsB =>
      have reads : RegistersAgree [.sp, .x21] a b := by
        intro r seen
        simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
        rcases seen with rfl | rfl
        · exact sp
        · exact scratch
      have first := range_agree_on (before := [.sp, .x21]) (after := [.sp, .x21])
        (by decide +kernel) frontA frontB liveA liveB pc sp reads
      have savedLiveA : savedA.status = .Running := by
        rw [savedAEffect]
        exact liveA
      have savedLiveB : savedB.status = .Running := by
        rw [savedBEffect]
        exact liveB
      have second := range_agree_on (before := [.sp, .x21]) (after := []) (by decide +kernel)
        backA backB savedLiveA savedLiveB (congrArg (· + 8#64) pc) sp first.2
      have done : savedA.pc = savedB.pc := by
        rw [savedAEffect, savedBEffect]
        exact congrArg (· + 8#64 + 8#64) pc
      have savedSp : savedA.sp = savedB.sp := by
        rw [savedAEffect, savedBEffect]
        exact sp
      have setup := (range_agree_on (before := []) (after := []) (by decide +kernel)
        (expand_later_pad_arguments savedA) (expand_later_pad_arguments savedB)
        savedLiveA savedLiveB done savedSp (by simp [RegistersAgree])).1
      have key := (range_agree_on (before := []) (after := []) (by decide +kernel)
        (expand_pad_key_pointer (laterPadArguments savedA)) (expand_pad_key_pointer (laterPadArguments savedB))
        savedLiveA savedLiveB (congrArg (· + 4#64) done) savedSp (by simp [RegistersAgree])).1
      rw [obsA, obsB, first.1, second.1, setup, key]

theorem InnerObservations.same_trace {a b msgA msgB : Arm64.State} {iteration : Nat}
    {xs ys : List InstructionObservation}
    (left : InnerObservations a msgA iteration xs) (right : InnerObservations b msgB iteration ys)
    (pc : a.pc = b.pc) (sp : a.sp = b.sp)
    (guardPC : (loopGuard a).pc = (loopGuard b).pc)
    (scratch : a.readReg64 .x21 = b.readReg64 .x21)
    (infoCount : a.readReg64 .x25 = b.readReg64 .x25)
    (counter : a.readReg64 .x24 = b.readReg64 .x24)
    (startA : a.status = .Running) (startB : b.status = .Running)
    (liveA : msgA.status = .Running) (liveB : msgB.status = .Running) :
    xs = ys := by
  have opened := expand_loop_guard_trace pc sp guardPC startA startB
  have tagged := expand_counter_trace guardPC sp scratch infoCount counter startA startB
    left.headerObs.tagWrite right.headerObs.tagWrite
  have tagPC : (counterWritten (loopGuard a)).pc = (counterWritten (loopGuard b)).pc := by
    change (loopGuard a).pc + (if a.readReg64 .x24 = 1#64 then 16#64 else 40#64) =
      (loopGuard b).pc + (if b.readReg64 .x24 = 1#64 then 16#64 else 40#64)
    rw [guardPC, counter]
  have tagScratch (s : Arm64.State) :
      (counterWritten (loopGuard s)).readReg64 .x21 = s.readReg64 .x21 := rfl
  have tagHeader := (range_agree_on (before := [.x21]) (after := [])
    (by by_cases zero : iteration = 0 <;> simp only [zero, if_true, if_false] <;> decide +kernel)
    left.headerObs.headerRun right.headerObs.headerRun left.headerLive right.headerLive tagPC sp
    (by
      intro r seen
      obtain rfl := List.mem_singleton.mp seen
      exact (tagScratch a).trans (scratch.trans (tagScratch b).symm))).1
  have headerSp : left.header.sp = right.header.sp := left.headerSp.trans (sp.trans right.headerSp.symm)
  have headerPC : left.header.pc = right.header.pc := by rw [left.headerPC, right.headerPC, pc]
  have headerScratch : left.header.readReg64 .x21 = right.header.readReg64 .x21 :=
    (left.headerRegs ⟨2, by decide⟩).trans (scratch.trans (right.headerRegs ⟨2, by decide⟩).symm)
  have address := address_trace left.addressObs right.addressObs headerPC headerSp
    left.headerLive right.headerLive headerScratch
  have pad : rangeEvents expand 0x140 16 left.padStart = rangeEvents expand 0x140 16 right.padStart := by
    apply (range_agree_on (before := [.x8, .x12]) (after := []) (by decide +kernel)
      left.padRun right.padRun liveA liveB
      (by rw [left.padPC, right.padPC, pc]) (left.padSp.trans (sp.trans right.padSp.symm)) ?_).1
    intro r seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · rw [left.padPointer, right.padPointer, headerScratch]
    · rw [left.keyPointer, right.keyPointer, sp]
  rw [left.shape, right.shape, left.headerObs.shape, right.headerObs.shape, opened, tagged, tagHeader, address, pad]

end Crypto.HKDFSHA256.ARM64
