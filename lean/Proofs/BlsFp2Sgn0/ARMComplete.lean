import Proofs.BlsFp2Sgn0.ARMResult

namespace Crypto.BlsFp2Sgn0.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells decodedEvents)
open Crypto.BlsFp2SignBit.ARM64 (transport_abi)

variable {base : Word} {c : Invocation base}

def stepBound : Nat := 1001

structure FullPath (c : Invocation base) (a b d e f h : List InstructionObservation) (mid last : State) : Prop where
  route : Route c a b d e mid last
  original : Crypto.BlsFpCanonical.ARM64.FrameRestored c.cpu (emitted last) (finished last)
  select : LinkedExecution (imageAt base) last f (emitted last)
  retire : LinkedExecution (imageAt base) (emitted last) h (finished last)
  selectCount : f.length = emit.length
  exitCount : h.length = epilogue.length
  selectObserves : f = decodedEvents emit last
  exitObserves : h = decodedEvents epilogue (emitted last)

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
  change 13 + b.length + 18 + e.length + 4 + 8 ≤ 1001
  omega

theorem full_path (c : Invocation base) : ∃ a b d e f h mid last, FullPath c a b d e f h mid last := by
  obtain ⟨a, b, d, e, mid, last, route⟩ := route_native c
  have held := route.linked
  have effect := route.emit
  have ready := route.return_frame
  have selectLive : (emitted last).status = .Running := effect.status.trans route.upperResult.live
  obtain ⟨stores, count, selects, selectedPath⟩ := emit_fragment route.resumes (held.keeps_code c.wrapperLoaded) selectLive
  have returnPC : (emitted last).pc = base + 140#64 := by
    rw [effect.pc, route.resumes, BitVec.add_assoc]
    rfl
  have live := ready.status.trans selectLive
  obtain ⟨exit, exits, observesExit, returnPath⟩ := return_fragment returnPC
    ((held.append selectedPath).keeps_code c.wrapperLoaded) live
  exact ⟨a, b, d, e, stores, exit, mid, last, ⟨route, ready, selectedPath, returnPath, count, exits, selects, observesExit⟩⟩

private theorem transport {before after : State}
    (cpu : CPUProjection before = CPUProjection after)
    (cells : SameCellsOn (scope base c.cpu).protected before.mem after.mem) (result : Result c before) : Result c after := by
  have valueAddress : after.mem.read64 (outputRegion c.cpu).base = before.mem.read64 (outputRegion c.cpu).base := by
    apply read64_eq_of_cells
    intro i
    exact (cells _ (.inr (.inr (caller_region_contains_offset _ c.outputValid _ i.isLt)))).symm
  refine ⟨valueAddress.trans result.value,
    (congrArg (fun s : State => s.readReg64 .x0) cpu).symm.trans result.statusCode, (congrArg State.pc cpu).symm.trans result.returns,
    (congrArg State.status cpu).symm.trans result.running, ?_, ?_⟩
  · exact transport_abi result.abi rfl cpu
  · exact fun p held outside => (cells p held).symm.trans (result.frame p held outside)

theorem run_checked (c : Invocation base) (env : c.Environment) :
    ∃ a b d e f h mid last out, FullPath c a b d e f h mid last ∧
      LinkedSchedule (imageAt base) env 0 c.cpu (observations a b d e f h) out ∧
      (observations a b d e f h).length ≤ stepBound ∧ Result c out ∧
      ∀ event ∈ observations a b d e f h, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  obtain ⟨a, b, d, e, f, h, mid, last, path⟩ := full_path c
  have serial := path.route.result path.original path.linked
  obtain ⟨out, scheduled, regs, held⟩ := path.linked.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨a, b, d, e, f, h, mid, last, out, path, scheduled, path.bounded, transport regs held serial,
    path.linked.borrowed_accesses c.permissions⟩

end Crypto.BlsFp2Sgn0.ARM64
