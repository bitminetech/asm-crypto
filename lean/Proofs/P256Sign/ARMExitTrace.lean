import Proofs.P256Sign.ARMExit

namespace Crypto.P256.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation InstructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.ModPow.ARM64 (fixedRegisters paired_flow operations checkedFlow)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.P256.PointLoad.ARM64 (compareModulus compare_effect)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open ECDH.ARM64 (run_append Reads)

set_option maxRecDepth 22000
set_option maxHeartbeats 3300000

theorem exhaustion_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (full : s.readReg64 .x23 = t.readReg64 .x23) :
    decodedEvents exhaustion s = decodedEvents exhaustion t := by
  change s.regs.regs 23#5 = t.regs.regs 23#5 at full
  simp (config := {decide := true}) [exhaustion,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execMoveWide,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,State.setPC,RegFile.read,RegFile.write,pc,sp,full]
  all_goals split <;> exact ⟨rfl,rfl⟩

theorem fetch_public (off : BitVec 12) {s t : State} (same : PublicRegisters [26] s t)
    (vs : s.status = .Running) (vt : t.status = .Running)
    (rs : Reads s.mem (s.sp + off.setWidth 64)) (rt : Reads t.mem (t.sp + off.setWidth 64)) :
    decodedEvents (fetchWords off) s = decodedEvents (fetchWords off) t ∧
    PublicRegisters [26,15] (runDecoded (fetchWords off) s) (runDecoded (fetchWords off) t) := by
  let plan := fixedRegisters [26,15] (fetchWords off)
  have shape : operations plan = fetchWords off := by rfl
  have ok : checkedFlow [26] plan = true := by rfl
  have noFlags : needsFlags (operations plan) = false := by rfl
  have ls := (fetch_effect s off rs).2.live.trans vs
  have lt := (fetch_effect t off rt).2.live.trans vt
  exact paired_flow plan same (by simp [noFlags]) ok (shape.symm ▸ ls) (shape.symm ▸ lt)

theorem recovery_public {s t : State} (same : PublicRegisters [26] s t) (a : Ready s) (b : Ready t)
    (rs : Reads s.mem (s.sp + 128#64)) (rt : Reads t.mem (t.sp + 128#64))
    : decodedEvents recovery s = decodedEvents recovery t := by
  have f := fetch_public 128 same a.live b.live rs rt
  have ready {u : State} (h : Ready u) (r : Reads u.mem (u.sp + 128#64)) :
      Ready (runDecoded (fetchWords 128) u) := by
    have k := (fetch_effect u 128 r).2
    have p : loadAt (runDecoded (fetchWords 128) u) = loadAt u := k.saved 26 (by decide) (by decide)
    exact ⟨k.live.trans h.live, by rw [k.memory,p]; exact h.readable,
      by rw [k.memory,p]; exact h.table⟩
  have pub : PublicRegisters [26] (runDecoded (fetchWords 128) s) (runDecoded (fetchWords 128) t) := by
    obtain ⟨x,y,z⟩ := f.2
    exact ⟨x,y,fun i h => z i (by simp at h; simp [h])⟩
  rw [recovery,decodedEvents_append,decodedEvents_append,f.1,reduction_public pub (ready a rs) (ready b rt)]

end Crypto.P256.Sign.ARM64
