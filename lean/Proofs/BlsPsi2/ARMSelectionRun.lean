import Proofs.BlsPsi2.ARMPlatform
import Proofs.BlsPsi2.ARMSelectStage
import Proofs.BlsPsi2.ARMThroughScale

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.BlsFp6Neg (fp2_bytes_agree)
open Crypto.BlsFp12Conjugate (copiedRegion)

def selectionState (second : Bool) (s : State) : State := selectMany (selectReady second s) 6

def selectionEvents (base sp point : Address) (second : Bool) : List InstructionObservation :=
  selectSetupEvents (base+BitVec.ofNat 64 (selectStart second)) sp ++
    selectEvents (base+BitVec.ofNat 64 (selectSite second)) sp (coordinateArea point (selectIndex second)).base
      (temporary point).base 6

structure SelectionResult (base : Address) (second finite : Bool) (s t : State) : Prop where
  pc : t.pc = base+BitVec.ofNat 64 (selectSite second+44)
  live : t.status = .Running
  stack : t.sp = s.sp
  point : t.readReg64 .x19 = s.readReg64 .x19
  platform : PlatformFrame s t
  mask : t.readReg64 .x20 = s.readReg64 .x20
  value : readCoordinate t.mem (coordinateArea (s.readReg64 .x19) (selectIndex second)).base =
    if finite then readCoordinate s.mem (temporary (s.readReg64 .x19)).base else
      readCoordinate s.mem (coordinateArea (s.readReg64 .x19) (selectIndex second)).base
  outside : ∀ p, ¬(coordinateArea (s.readReg64 .x19) (selectIndex second)).Contains p →
    t.mem.cells p = s.mem.cells p

attribute [local irreducible] selectMany selectReady in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem run_selection {base : Address} (c : Invocation base) {s : State} {past}
    (prior : LinkedExecution (imageAt base) c.cpu past s) (second finite : Bool)
    (pc : s.pc = base+BitVec.ofNat 64 (selectStart second)) (live : s.status = .Running)
    (pt : s.readReg64 .x19 = c.cpu.readReg64 .x0) (mask : s.readReg64 .x20 = finiteMask finite) :
    LinkedExecution (imageAt base) s (selectionEvents base s.sp (s.readReg64 .x19) second)
      (selectionState second s) ∧ SelectionResult base second finite s (selectionState second s) := by
  let ready := selectReady second s
  have enter := select_setup_effect second s
  have can := select_ready_rights c second pt
    (fun p h => keeps_read prior p 1 (c.readPoint p h))
    (fun p h => keeps_write prior p 1 (c.writePoint p h))
  have first := select_setup_linked second pc (prior.keeps_code (c.loaded .wrapper)) live
  have located : ready.pc = base+BitVec.ofNat 64 (selectSite second) := by
    rw [enter.pc,pc,BitVec.add_assoc]
    cases second <;> rfl
  have active := enter.active.trans live
  have flag := enter.mask.trans mask
  have steps := select_many_linked second located (first.keeps_code (prior.keeps_code (c.loaded .wrapper)))
    active can finite flag enter.count 6 (by decide)
  have selected := select_many can finite flag enter.count 6 (by decide)
  rw [located,enter.sp,enter.dst,enter.src] at steps
  rw [pc] at first
  refine ⟨first.append steps,⟨?_,selected.active.trans active,selected.stack.trans enter.sp,
    selected.point.trans enter.point,enter.platform.trans selected.platform,selected.mask.trans enter.mask,?_,?_⟩⟩
  · change (selectMany ready 6).pc = _
    rw [selected.pc,if_pos rfl,located,BitVec.ofNat_add,BitVec.add_assoc]
  · have coord := congrArg BlsFp2Add.Coefficients.values (selected_coordinate selected can)
    change readCoordinate _ _ = readCoordinate _ _ at coord
    rw [enter.dst,enter.src,enter.memory] at coord
    change readCoordinate (selectMany ready 6).mem _ = _
    exact coord.trans (by cases finite <;> rfl)
  · intro p h
    change (selectMany ready 6).mem.cells p = _
    rw [selected.mem]
    have fit : ¬(copiedRegion (ready.readReg64 .x13) 12).Contains p := by
      change ¬(⟨ready.readReg64 .x13,96⟩ : Region).Contains p
      rw [enter.dst]
      exact h
    have dist := caller_outside_delta _ can.dst p fit
    exact (writeWords_outside _ _ _ 12 p dist).trans (congrArg (fun mem => mem.cells p) enter.memory)

end Crypto.BlsPsi2.ARM64
