import Proofs.BlsFp2SignBit.ARMStandardResult
import Proofs.BlsFp2SignBit.ARMStandardInstructionTrace

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256.ARM64 (restoreCode read64_eq_of_cells decodedEvents)

variable {base : Word} {c : Invocation base}

def stepBound : Nat := 1080

structure FullPath (c : Invocation base) (a b d e f h : List InstructionObservation) (mid last : State) : Prop where
  route : Route c a b d e mid last
  grants : SelectGrants last
  original : Crypto.BlsFpCanonical.ARM64.FrameRestored c.cpu (selected last) (finished last)
  select : LinkedExecution (imageAt base) last f (selected last)
  retire : LinkedExecution (imageAt base) (selected last) h (finished last)
  selectCount : f.length = selectSign.length
  exitCount : h.length = returnCode.length
  selectObserves : f = decodedEvents selectSign last
  exitObserves : h = decodedEvents returnCode (selected last)

def observations (a b d e f h : List InstructionObservation) := a ++ b ++ d ++ e ++ f ++ h

theorem FullPath.linked {a b d e f h : List InstructionObservation} {mid last : State}
    (p : FullPath c a b d e f h mid last) :
    LinkedExecution (imageAt base) c.cpu (observations a b d e f h) (finished last) :=
  (p.route.linked.append p.select).append p.retire

theorem FullPath.bounded {a b d e f h : List InstructionObservation} {mid last : State}
    (p : FullPath c a b d e f h mid last) : (observations a b d e f h).length ≤ stepBound := by
  simp only [observations, List.length_append, p.route.firstCount, p.route.secondCount, p.selectCount, p.exitCount]
  have lo := p.route.lowerTrace.length_le
  have hi := p.route.upperTrace.length_le
  change 12 + b.length + 3 + e.length + 16 + 8 ≤ 1080
  omega

theorem full_path (c : Invocation base) : ∃ a b d e f h mid last, FullPath c a b d e f h mid last := by
  obtain ⟨a, b, d, e, mid, last, route⟩ := route_native c
  have held := route.linked
  have grant := final_grants held route.stack route.source route.target
  have effect := select_effect last grant
  have ready := return_ready held grant route.stack route.target route.saved
  have selectLive : (selected last).status = .Running := effect.status.trans route.upperResult.status
  obtain ⟨stores, count, selects, selectedPath⟩ := select_fragment route.resumes (held.keeps_code c.wrapperLoaded) selectLive
  have returnPC : (selected last).pc = base + 124#64 := by
    rw [effect.pc, route.resumes, BitVec.add_assoc]
    rfl
  have live := ready.status.trans selectLive
  obtain ⟨exit, exits, observesExit, returnPath⟩ := return_fragment returnPC
    ((held.append selectedPath).keeps_code c.wrapperLoaded) live
  exact ⟨a, b, d, e, stores, exit, mid, last, ⟨route, grant, ready, selectedPath, returnPath, count, exits, selects, observesExit⟩⟩

private theorem transport {before after : State}
    (cpu : CPUProjection before = CPUProjection after)
    (cells : SameCellsOn (scope base c.cpu).protected before.mem after.mem) (result : Result c before) : Result c after := by
  have valueAddress : after.mem.read64 (outputRegion c.cpu).base = before.mem.read64 (outputRegion c.cpu).base := by
    apply read64_eq_of_cells
    intro i
    exact (cells _ (.inr (.inr (caller_region_contains_offset _ c.outputValid _ i.isLt)))).symm
  refine ⟨valueAddress.trans result.value, (projection_read64 _ _ ▸ congrArg (fun s : State => s.readReg64 .x0) cpu).symm.trans result.statusCode, (congrArg State.pc cpu).symm.trans result.returns,
    (congrArg State.status cpu).symm.trans result.running, ?_, ?_⟩
  · exact transport_abi result.abi rfl cpu
  · exact fun p held outside => (cells p held).symm.trans (result.frame p held outside)

theorem run_checked (c : Invocation base) (env : c.Environment) :
    ∃ a b d e f h mid last out, FullPath c a b d e f h mid last ∧
      LinkedSchedule (imageAt base) env 0 c.cpu (observations a b d e f h) out ∧
      (observations a b d e f h).length ≤ stepBound ∧ Result c out ∧
      ∀ event ∈ observations a b d e f h, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  obtain ⟨a, b, d, e, f, h, mid, last, path⟩ := full_path c
  have status := return_status path.route.linked path.grants path.route.stack
  have serial := path.route.result path.grants path.original status path.linked
  obtain ⟨out, scheduled, regs, held⟩ := path.linked.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨a, b, d, e, f, h, mid, last, out, path, scheduled, path.bounded, transport regs held serial,
    path.linked.borrowed_accesses c.permissions⟩

end Crypto.BlsFp2SignBit.ARM64.StandardCall
