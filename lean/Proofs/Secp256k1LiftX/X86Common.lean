import Proofs.Secp256k1LiftX.X86Body

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 360000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (storeCoordinate)

structure SamePublic (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  input : (inputBuffer s).base = (inputBuffer t).base
  output : (outputBuffer s).base = (outputBuffer t).base
  bytes : inputBytes s = inputBytes t
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

theorem SamePublic.tag {s t : Cpu} (h : SamePublic s t) : keyTag s = keyTag t := by
  have eq := congrArg (fun v : Vector UInt8 33 => v[0]) h.bytes
  change (inputBytes s)[0] = (inputBytes t)[0] at eq
  rw [inputBytes,inputBytes,tag_at,tag_at] at eq
  exact congrArg UInt8.toBitVec eq

theorem SamePublic.x {s t : Cpu} (h : SamePublic s t) : keyX s = keyX t := by
  have eq := congrArg xValue h.bytes
  rw [inputBytes,inputBytes,LiftX.coordinate_at,LiftX.coordinate_at] at eq
  exact eq

theorem SamePublic.work_eq {s t : Cpu} (h : SamePublic s t) : work s = work t := by
  have same : outputBuffer s = outputBuffer t := congrArg (fun p => Region.mk p 96) h.output
  unfold work localsArea stackBuffer
  rw [h.stack,same]

theorem SamePublic.actions_eq {s t : Cpu} (h : SamePublic s t) :
    actions (rootBit s) (matchesTag s) = actions (rootBit t) (matchesTag t) := by
  unfold rootBit matchesTag
  rw [h.x,h.tag]

def bodyBound := prologue.length + checkX.length + (storeCoordinate 0 4).length + arithmeticBound

theorem Observed.bound {base : BitVec 64} {a : Authority} {s : Cpu} {tr} (obs : Observed base a s tr) : tr.length ≤ bodyBound := by
  have start : (startTrace s).length = prologue.length := parent_trace_length _ _
  have check : (rangeTrace s).length = checkX.length := parent_trace_length _ _
  have stage : (stageTrace (parsed s)).length = (storeCoordinate 0 4).length := parent_trace_length _ _
  unfold bodyBound
  cases obs with
  | badTag _ => rw [start]; exact Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  | badX _ _ => rw [List.length_append,start,check]; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  | checked _ _ run =>
    simp only [List.length_append,start,check,stage]
    exact Nat.add_le_add_left (run.bound.trans (actions_bound _ _)) _

end Crypto.Secp256k1.LiftX.X86_64
