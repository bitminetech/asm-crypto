import Proofs.BlsPsi.ARMSelectionValue
import Proofs.BlsPsi.ARMNormalizedCandidate
import Proofs.BlsPsi.ARMSelectionStage
import Proofs.BlsPsi.ARMFinish

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsPsi2 (readCoordinate readState atInfinity coordinate_valid coordinate_inside coordinateArea)
open Crypto.BlsFp12Conjugate (copyWords copied_outside)
open Crypto.BlsPsi2.ARM64 (PlatformFrame keepX18)
open Crypto.BlsFpNeg (ofLE_words)

structure ThroughSelection {base : Address} (c : Invocation base) (s : State) : Prop where
  exit : ReadyToLeave c s
  value : readState s.mem (resultArea c.cpu).base = reference (originalPoint c.cpu)
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(resultArea c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p

def selection_tail (s : State) := selectMany (selectReady s) 18

set_option maxRecDepth 18000 in
private theorem selection_result {base : Address} (c : Invocation base) {s prep out : State}
    (ready : CandidateReady c s) (params : SelectArguments s prep)
    (site : prep.pc = base+332#64)
    (progress : SelectedMany prep out (!(atInfinity (originalPoint c.cpu))) 18)
    (registerFrame : PlatformFrame s prep) : ThroughSelection c out := by
  have stack : out.sp = c.cpu.sp-384#64 := progress.stack.trans (params.sp.trans ready.stack)
  have pc : out.pc = base+376#64 := by rw [progress.pc,if_pos rfl,site,BitVec.add_assoc]; rfl
  have platform := ready.platform.trans (registerFrame.trans progress.platform)
  have resultRegister : prep.readReg64 .x16 = (resultArea c.cpu).base := params.result.trans ready.output
  have originalRegister : prep.readReg64 .x13 = (pointArea c.cpu).base := params.source.trans ready.input
  let finite := !(atInfinity (originalPoint c.cpu))
  have cells : out.mem = copyWords s.mem (resultArea c.cpu).base (if finite then s.sp else (pointArea c.cpu).base) 36 := by
    rw [progress.mem,resultRegister,params.mem]
    unfold copyWords
    have values : selected prep finite = (fun i => s.mem.read64
        ((if finite then s.sp else (pointArea c.cpu).base)+BitVec.ofNat 64 (8 * i))) := by
      funext i
      rw [selected,params.mem,params.candidate,originalRegister]
    exact congrArg (fun words => Crypto.HMACSHA256.ARM64.writeWords s.mem (resultArea c.cpu).base words 36) values
  have value : readState out.mem (resultArea c.cpu).base = reference (originalPoint c.cpu) := by
    rw [cells,copy_result_state]
    exact choose_candidate ready
  have keep (p : Address) (outside : ¬(resultArea c.cpu).Contains p) : out.mem.cells p = s.mem.cells p := by
    rw [cells]
    exact copied_outside s.mem (resultArea c.cpu).base _ 36 c.resultValid p outside
  refine ⟨⟨pc,stack,progress.active.trans (params.live.trans ready.live),platform,?_⟩,value,?_⟩
  · intro p save
    exact (keep p (fun h => c.stackResult p ⟨saved_inside c save,h⟩)).trans (ready.savedFrame p save)
  · intro p frame output
    exact (keep p output).trans (ready.outside p frame)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem selection_stage {base : Address} (c : Invocation base) {s : State} {history}
    (prior : LinkedExecution (imageAt base) c.cpu history s) (ready : CandidateReady c s) :
    ∃ events, events =
      selectSetupEvents s.pc s.sp ++ selectEvents (base+332#64) s.sp (c.cpu.readReg64 .x0) s.sp (c.cpu.readReg64 .x1) 18 ∧
      LinkedExecution (imageAt base) s events (selection_tail s) ∧ ThroughSelection c (selection_tail s) := by
  let prep := selectReady s
  let finite := !(atInfinity (originalPoint c.cpu))
  let out := selection_tail s
  have params : SelectArguments s prep := select_arguments s
  have setup := select_setup_linked ready.pc ready.live (prior.keeps_code (c.loaded .wrapper))
  have site : prep.pc = base+332#64 := by rw [params.pc,ready.pc,BitVec.add_assoc]; rfl
  have src : prep.readReg64 .x13 = c.cpu.readReg64 .x0 := params.source.trans ready.input
  have output : prep.readReg64 .x16 = c.cpu.readReg64 .x1 := params.result.trans ready.output
  have work : prep.readReg64 .x14 = prep.sp := params.candidate.trans params.sp.symm
  have rights := select_access c (prior.append setup) (params.sp.trans ready.stack) src work output
  have mask : prep.readReg64 .x22 = BlsPsi2.finiteMask finite := params.mask.trans ready.finiteMask
  have selectPath := select_many_linked site
    (setup.keeps_code (prior.keeps_code (c.loaded .wrapper))) (params.live.trans ready.live) rights finite mask params.counter 18 (by decide)
  have done : SelectedMany prep out finite 18 := select_many rights finite mask params.counter 18 (by decide)
  rw [site,params.sp,src,params.candidate,output] at selectPath
  have registerFrame : PlatformFrame s prep :=
    Crypto.AES128CTR.ARM64.decoded_register_frame keepX18 selectArgs s (by decide +kernel)
  exact ⟨_,rfl,setup.append selectPath,selection_result c ready params site done registerFrame⟩

end Crypto.BlsPsi.ARM64
