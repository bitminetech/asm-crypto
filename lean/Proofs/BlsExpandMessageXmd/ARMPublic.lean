import Proofs.BlsExpandMessageXmd.ARMEvents
import Proofs.BlsExpandMessageXmd.ARMStable

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsExpandMessageXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.BlsXmd hiding State
open Crypto.BlsXmd.ARM64 (outer addr Address fragment)
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents saveCode restoreCode)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted localInstruction)

/-- No message payload, DST payload or scratch contents are present. -/
structure Public (s t : State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  p0 : s.readReg64 .x0 = t.readReg64 .x0
  p1 : s.readReg64 .x1 = t.readReg64 .x1
  p2 : s.readReg64 .x2 = t.readReg64 .x2
  p3 : s.readReg64 .x3 = t.readReg64 .x3
  p4 : s.readReg64 .x4 = t.readReg64 .x4
  msgEq : msg s = msg t
  dstEq : dst s = dst t
  lenEq : len s = len t
  workEq : work s = work t
  outputEq : outSize s = outSize t

variable {s t : State}

theorem Public.route_eq (same : Public s t) : route s = route t := by
  rw [route,route,same.msgEq,same.dstEq,same.lenEq,same.workEq,same.outputEq]

private theorem agree {a b x y q r : Word} {l m : List (List DataAccess)}
    (pc : a = b) (sp : x = y) (target : q = r) (data : l = m) :
    observations a x q l = observations b y r m := by rw [pc,sp,target,data]

private theorem plus {a b x y : Word} (pc : a = b) (tail : x = y) : a+x = b+y := by rw [pc,tail]

theorem Public.stage1_pc (same : Public s t) : (stage1 s).pc = (stage1 t).pc := by
  have dist : (if (len s).toNat > maxLength then 100#64 else 16#64) = (if (len t).toNat > maxLength then 100#64 else 16#64) := by
    rw [same.lenEq]
  exact plus same.pc dist

theorem Public.stage1_events (same : Public s t) (rs : Readable s) (rt : Readable t) :
    decodedEvents lengthGate s = decodedEvents lengthGate t := by
  have data : ([load (s.readReg64 .x2),[],[]] : List (List DataAccess)) = [load (t.readReg64 .x2),[],[]] := by
    rw [same.p2]
  exact (length_events s rs).trans ((agree same.pc same.sp same.stage1_pc data).trans
    (length_events t rt).symm)

theorem Public.stage2_pc (same : Public s t) : (stage2 s).pc = (stage2 t).pc := by
  have dist : (if (msg s + dst s).toNat < (dst s).toNat then 116#64 else 16#64) = (if (msg t + dst t).toNat < (dst t).toNat then 116#64 else 16#64) := by
    rw [same.msgEq,same.dstEq]
  exact plus same.stage1_pc dist

theorem Public.stage2_events (same : Public s t) (rs : Readable s) (rt : Readable t) :
    decodedEvents countsGate (stage1 s) = decodedEvents countsGate (stage1 t) := by
  have data : ([load (s.readReg64 .x0+16#64),load (s.readReg64 .x1+16#64),[]] : List (List DataAccess)) = [load (t.readReg64 .x0+16#64),load (t.readReg64 .x1+16#64),[]] := by
    rw [same.p0,same.p1]
  exact (counts_events (stage1 s) ((stable1 s).readable rs)).trans ((agree same.stage1_pc same.sp same.stage2_pc data).trans
    (counts_events (stage1 t) ((stable1 t).readable rt)).symm)

theorem Public.stage3_pc (same : Public s t) : (stage3 s).pc = (stage3 t).pc := by
  have dist : (if (msg s + dst s + 4096).toNat < 4096 then 100#64 else 8#64) = (if (msg t + dst t + 4096).toNat < 4096 then 100#64 else 8#64) := by
    rw [same.msgEq,same.dstEq]
  exact plus same.stage2_pc dist

theorem Public.stage3_events (same : Public s t) (_rs : Readable s) (_rt : Readable t) :
    decodedEvents fixedGate (stage2 s) = decodedEvents fixedGate (stage2 t) := by
  have data : ([[]] : List (List DataAccess)) = [[]] := by
    rfl
  exact (fixed_events (stage2 s)).trans ((agree same.stage2_pc same.sp same.stage3_pc data).trans
    (fixed_events (stage2 t)).symm)

theorem Public.stage4_pc (same : Public s t) : (stage4 s).pc = (stage4 t).pc := by
  have dist : (if (work s).toNat < (msg s + dst s + 4096).toNat then 92#64 else 12#64) = (if (work t).toNat < (msg t + dst t + 4096).toNat then 92#64 else 12#64) := by
    rw [same.workEq,same.msgEq,same.dstEq]
  exact plus same.stage3_pc dist

theorem Public.stage4_events (same : Public s t) (rs : Readable s) (rt : Readable t) :
    decodedEvents scratchGate (stage3 s) = decodedEvents scratchGate (stage3 t) := by
  have data : ([load (s.readReg64 .x3),[]] : List (List DataAccess)) = [load (t.readReg64 .x3),[]] := by
    rw [same.p3]
  exact (scratch_events (stage3 s) ((stable3 s).readable rs)).trans ((agree same.stage3_pc same.sp same.stage4_pc data).trans
    (scratch_events (stage3 t) ((stable3 t).readable rt)).symm)

theorem Public.stage5_pc (same : Public s t) : (stage5 s).pc = (stage5 t).pc := by
  have dist : (if (outSize s).toNat < (len s + 24).toNat then 80#64 else 16#64) = (if (outSize t).toNat < (len t + 24).toNat then 80#64 else 16#64) := by
    rw [same.outputEq,same.lenEq]
  exact plus same.stage4_pc dist

theorem Public.stage5_events (same : Public s t) (rs : Readable s) (rt : Readable t) :
    decodedEvents outputGate (stage4 s) = decodedEvents outputGate (stage4 t) := by
  have data : ([[],load (s.readReg64 .x4),[]] : List (List DataAccess)) = [[],load (t.readReg64 .x4),[]] := by
    rw [same.p4]
  exact (output_events (stage4 s) ((stable4 s).readable rs)).trans ((agree same.stage4_pc same.sp same.stage5_pc data).trans
    (output_events (stage4 t) ((stable4 t).readable rt)).symm)

theorem Public.trace (same : Public s t) (rs : Readable s) (rt : Readable t) :
    gateEvents s (route s) = gateEvents t (route t) := by
  rw [same.route_eq]
  cases route t <;> simp only [gateEvents,same.stage1_events rs rt,same.stage2_events rs rt,
    same.stage3_events rs rt,same.stage4_events rs rt,same.stage5_events rs rt]

#print axioms Public.route_eq
#print axioms Public.stage1_pc
#print axioms Public.stage1_events
#print axioms Public.stage2_pc
#print axioms Public.stage2_events
#print axioms Public.stage3_pc
#print axioms Public.stage3_events
#print axioms Public.stage4_pc
#print axioms Public.stage4_events
#print axioms Public.stage5_pc
#print axioms Public.stage5_events
#print axioms Public.trace

end Crypto.BlsExpandMessageXmd.ARM64
