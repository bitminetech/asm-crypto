import Proofs.BlsG1InSubgroup.ARMComparePublic

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

theorem suffix_trace {s t : State}
    (readS : Reads s.mem (Probe.sum.address s)) (readT : Reads t.mem (Probe.sum.address t))
    (writeS : s.mem.canWrite (s.readReg64 .x20) 8 = true)
    (writeT : t.mem.canWrite (t.readReg64 .x20) 8 = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (output : s.readReg64 .x20 = t.readReg64 .x20) :
    decodedEvents (StartProbe.sum.code ++ resultTail) s =
      decodedEvents (StartProbe.sum.code ++ resultTail) t := by
  have sumAddr : StartProbe.sum.scan.address s = StartProbe.sum.scan.address t := congrArg (· + 144#64) sp
  have sumTrace : decodedEvents StartProbe.sum.code s = decodedEvents StartProbe.sum.code t := by
    rw [StartProbe.sum.observations s readS, StartProbe.sum.observations t readT, pc, sp, sumAddr]
  let left := runDecoded StartProbe.sum.code s
  let right := runDecoded StartProbe.sum.code t
  have effectS := probe_frame StartProbe.sum s readS
  have effectT := probe_frame StartProbe.sum t readT
  have addrS : left.readReg64 .x20 = s.readReg64 .x20 :=
    (decoded_register_frame (fun r => r == 20) StartProbe.sum.code s (by decide +kernel)).regs 20 (by decide)
  have addrT : right.readReg64 .x20 = t.readReg64 .x20 :=
    (decoded_register_frame (fun r => r == 20) StartProbe.sum.code t (by decide +kernel)).regs 20 (by decide)
  have grantedS : left.mem.canWrite (left.readReg64 .x20) 8 = true := by
    rw [show left.mem = s.mem from effectS.mem, addrS]; exact writeS
  have grantedT : right.mem.canWrite (right.readReg64 .x20) 8 = true := by
    rw [show right.mem = t.mem from effectT.mem, addrT]; exact writeT
  have tailTrace : decodedEvents resultTail left = decodedEvents resultTail right := by
    rw [store_observations left grantedS, store_observations right grantedT,
      show left.pc = s.pc + 52#64 from effectS.pc, show right.pc = t.pc + 52#64 from effectT.pc,
      show left.sp = s.sp from effectS.sp, show right.sp = t.sp from effectT.sp,
      pc, sp, addrS, addrT, output]
  rw [decodedEvents_append, decodedEvents_append, sumTrace, tailTrace]

end Crypto.BlsG1InSubgroup.ARM64
