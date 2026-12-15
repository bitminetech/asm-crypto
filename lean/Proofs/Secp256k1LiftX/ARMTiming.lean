import Proofs.Secp256k1LiftX.ARMPrefix

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 460000

open Crypto.ARM64.Linked (LinkedExecution)
open Arm64 (Instr)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length decodedEvents_append)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.P256.ModPow.ARM64 (PublicFlow fixedRegisters operations checkedFlow paired_flow)
open Crypto.ARM64.Imported (instructionObservation)


open Crypto.P256.PointLoad.ARM64 (checkCore coordinate_reads_public check_core_effect
  PublicAddresses storeCoordinate)

theorem range_public {base : BitVec 64} {s t : State} (left : Invocation base s) (right : Invocation base t)
    (same : SamePublic s t) (aok : accepted (keyTag s)) (bok : accepted (keyTag t)) :
    rangeTrace s = rangeTrace t := by
  have a := left.tag_ok aok
  have b := right.tag_ok bok
  have r := left.dispatched.regs
  have q := right.dispatched.regs
  have pub : PublicAddresses (dispatch s) (dispatch t) :=
    ⟨a.trans b.symm,r.stack.trans ((congrArg (fun w => w.locals.base) same.work_eq).trans q.stack.symm),
     r.output.trans (same.output.trans q.output.symm),r.input.trans (same.input.trans q.input.symm),
     r.pool.trans q.pool.symm⟩
  have x := check_core_effect (dispatch s) 1 left.range_grants.1 left.range_grants.2
  have y := check_core_effect (dispatch t) 1 right.range_grants.1 right.range_grants.2
  have reads : decodedEvents (checkCore 1) (dispatch s) = decodedEvents (checkCore 1) (dispatch t) :=
    coordinate_reads_public pub .x (x.running.trans r.live) (y.running.trans q.live)
  have pc : (parsed s).pc = (parsed t).pc := by rw [(left.parse a).next,(right.parse b).next,same.x]
  have sp : (parsed s).sp = (parsed t).sp := by
    rw [(left.parse a).engine.regs.stack,(right.parse b).engine.regs.stack]
    exact congrArg (fun w => w.locals.base) same.work_eq
  simp only [parsed,checkX,Crypto.Poly1305.ARM64.run_append] at pc sp
  let u := runDecoded (checkCore 1) (dispatch s)
  let v := runDecoded (checkCore 1) (dispatch t)
  change (Arm64.execInstWithSvc Arm64.noSyscalls xReject u).pc =
    (Arm64.execInstWithSvc Arm64.noSyscalls xReject v).pc at pc
  change (Arm64.execInstWithSvc Arm64.noSyscalls xReject u).sp =
    (Arm64.execInstWithSvc Arm64.noSyscalls xReject v).sp at sp
  have here : u.pc = v.pc := by unfold u v; rw [x.pc,y.pc,pub.pc]
  have stack : u.sp = v.sp := x.stack.trans (pub.stack.trans y.stack.symm)
  have tail : decodedEvents [xReject] u = decodedEvents [xReject] v := by
    change [instructionObservation xReject u] = [instructionObservation xReject v]
    have none (s : State) : Crypto.ARM64.Imported.dataAccesses xReject s = [] := rfl
    simp only [instructionObservation,here,stack,pc,sp,none]
  rw [rangeTrace,rangeTrace,checkX,decodedEvents_append,decodedEvents_append,reads]
  exact congrArg (List.append _) tail

private def saveFlow : PublicFlow := fixedRegisters [15] (storeCoordinate 0)

theorem stage_public {base : BitVec 64} {s t : State} (left : Invocation base s) (right : Invocation base t)
    (same : SamePublic s t) (aok : accepted (keyTag s)) (bok : accepted (keyTag t))
    (small : keyX s < prime) (other : keyX t < prime) :
    stageTrace (parsed s) = stageTrace (parsed t) := by
  have p := left.tag_ok aok
  have q := right.tag_ok bok
  have x := left.parse p
  have y := right.parse q
  have pcs : (parsed s).pc = (parsed t).pc := by rw [x.next,y.next,same.x]
  have stack := x.engine.regs.stack.trans ((congrArg (fun w => w.locals.base) same.work_eq).trans y.engine.regs.stack.symm)
  have pair : PublicRegisters [] (parsed s) (parsed t) := ⟨pcs,stack,by simp⟩
  have liveA := (left.stage_path (left.start_path.append (left.parse_path p)) x small).2.1.regs.live
  have liveB := (right.stage_path (right.start_path.append (right.parse_path q)) y other).2.1.regs.live
  have flags : needsFlags (operations saveFlow) = false := by decide +kernel
  exact (paired_flow saveFlow pair (fun h => by rw [flags] at h; contradiction)
    (by decide +kernel) liveA liveB).1

theorem Observed.public_trace {base : BitVec 64} {s t : State} {p q}
    (left : Invocation base s) (right : Invocation base t) (same : SamePublic s t)
    (first : Observed base s p) (second : Observed base t q) : p = q := by
  have start := start_public left right same
  have tag : accepted (keyTag s) ↔ accepted (keyTag t) := by rw [same.tag]
  have small : keyX s < prime ↔ keyX t < prime := by rw [same.x]
  cases first with
  | badTag bad =>
    cases second with
    | badTag _ => exact start
    | badX ok _ | checked ok _ _ => exact (bad (tag.mpr ok)).elim
  | badX ok large =>
    cases second with
    | badTag bad => exact (bad (tag.mp ok)).elim
    | badX ok' _ => exact congrArg₂ List.append start (range_public left right same ok ok')
    | checked _ h _ => exact (large (small.mpr h)).elim
  | checked ok h obs =>
    cases second with
    | badTag bad => exact (bad (tag.mp ok)).elim
    | badX _ large => exact (large (small.mp h)).elim
    | checked ok' h' rest =>
      rw [same.actions_eq] at obs
      have eq := Recorded.public_trace left right same.work_eq obs rest
      rw [start,range_public left right same ok ok',stage_public left right same ok ok' h h',eq]

end Crypto.Secp256k1.LiftX.ARM64
