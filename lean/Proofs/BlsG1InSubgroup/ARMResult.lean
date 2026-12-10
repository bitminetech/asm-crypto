import Proofs.BlsG1InSubgroup.ARMComparePredicates

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Add.ARM64 (boolWord)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

/-- Replay the final probe and output store of the actual wrapper. -/
theorem finish_membership {base : Word} {s : State} {pInf finiteAndSameX : Bool}
    (site : s.pc = base + 432#64) (loaded : (wrapperImageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) (write : s.mem.canWrite (s.readReg64 .x20) 8 = true)
    (read : Reads s.mem (Probe.sum.address s))
    (infinite : s.readReg64 .x21 = boolWord pInf)
    (x : s.readReg64 .x22 = boolWord finiteAndSameX) :
    ∃ t events, LinkedExecution (wrapperImageAt base) s events t ∧
      StoredBit base s t
        (pInf || (finiteAndSameX && ((readWords s.mem (Probe.sum.address s)).value == 0))) ∧
      events = decodedEvents (StartProbe.sum.code ++ resultTail) s := by
  obtain ⟨probed, probeTrace, probeRun, effect, _, output, _, flag, decoded, trace⟩ :=
    start_probe StartProbe.sum site loaded live read
  have stable := decoded_register_frame (fun r => r == 21 || r == 22)
    StartProbe.sum.code s (by decide +kernel)
  have pFlag : probed.readReg64 .x21 = boolWord pInf := by
    rw [decoded]
    exact (stable.regs 21 (by decide)).trans infinite
  have xFlag : probed.readReg64 .x22 = boolWord finiteAndSameX := by
    rw [decoded]
    exact (stable.regs 22 (by decide)).trans x
  have atTail : probed.pc = base + 484#64 := by
    rw [effect.pc, site, BitVec.add_assoc]
    rfl
  have canWrite : probed.mem.canWrite (probed.readReg64 .x20) 8 = true := by
    rw [effect.mem, output]
    exact write
  obtain ⟨t, storeTrace, storeRun, stored, replay⟩ :=
    store_membership atTail (by rw [effect.mem]; exact loaded) (effect.live.trans live) canWrite pFlag xFlag flag
  refine ⟨t, probeTrace ++ storeTrace, probeRun.append storeRun, ?_, ?_⟩
  · exact ⟨stored.pc, by rw [stored.memory, effect.mem, output]; rfl,
      stored.stack.trans effect.sp, stored.status, stored.live⟩
  · rw [trace, replay.decoded_events, decoded]
    exact (Crypto.HMACSHA256.ARM64.decodedEvents_append _ _ _).symm

end Crypto.BlsG1InSubgroup.ARM64
