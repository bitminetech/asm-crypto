import Proofs.HKDFSHA256.ARM64ExpandProfileObserved
import Proofs.HKDFSHA256.ARM64ExpandProfileSchedule

namespace Crypto.HKDFSHA256.ARM64

open Crypto.Baseline Crypto.ARM64.Imported Crypto.Reference
open Crypto.ARM64.CallFrame (State)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside)
open Crypto.HMACSHA256.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

private theorem ProfileInvocation.accessible_code {fast os base} (a : ProfileInvocation fast os base) :
    ∀ i < (program (expandProfileSHA fast os base)).code.length,
      a.scope.protected (expandProfileSHA fast os base + BitVec.ofNat 64 i) := by
  intro j hj
  have fits : 896 ≤ (profileSHAText fast os (expandProfileKeyBase base)).bytes := by
    cases fast
    · exact Nat.le_refl 896
    · exact (show 896 ≤ 960 by decide)
  rw [program_code_length] at hj
  have hit := caller_region_contains_offset _ a.caller.shaValid j (hj.trans_le fits)
  exact .inl (.inl (.inr (.inr (.inr hit))))

noncomputable def ProfileInvocation.view {fast os base} (a : ProfileInvocation fast os base) :
    ProfileInvocation fast os base := by
  let m := a.state.cpu.mem
  let scope := a.scope
  let viewed := a.state.cpu.setMem (finishRestrictedMemory scope m)
  have encoded {ptr v} (old : EncodedByteList m ptr v) : EncodedByteList viewed.mem ptr v := by
    refine ⟨(finish_restricted_read64 scope m _).trans old.size,
      (finish_restricted_read64 scope m _).trans old.offset,
      (finish_restricted_read64 scope m _).trans old.count, ?_⟩
    intro i
    exact (finish_restricted_read8 scope m _).trans (old.bytes i)
  have shaCode : (finishSHAProgram fast (expandProfileSHA fast os base)).CodeLoaded viewed.mem := by
    apply finish_restricted_code a.caller.shaLoaded
    intro j hj
    cases fast
    · exact a.accessible_code j hj
    · have present := caller_region_contains_offset _ a.caller.shaValid j hj
      exact .inl (.inl (.inr (.inr (.inr present))))
  have wrapperCode : (expandProgram base).CodeLoaded viewed.mem := by
    apply finish_restricted_code a.caller.loaded
    intro j hj
    refine .inl (.inl (.inl ?_))
    have fits := (codeLoaded_iff.mp a.caller.loaded).2.1
    have sz : (expandProgram base).code.length = expand.image.size := by simp [expandProgram, programAt]
    change (routineAddress base expand).toNat + (expandProgram base).code.length ≤ 2 ^ 64 at fits
    rw [sz] at fits hj
    exact caller_region_contains_offset ⟨routineAddress base expand, expand.image.size⟩ fits j hj
  have keyCode : (programAt (Crypto.HMACSHA256.KeyProfile.armKey os fast)
      (expandProfileKeyBase base)).CodeLoaded viewed.mem := by
    apply finish_restricted_code a.caller.keyLoaded
    intro j hj
    have size : j < (profileKeyText fast os (expandProfileKeyBase base)).bytes := by
      simpa only [programAt, List.length_map, Array.length_toList, profileKeyText] using hj
    exact .inl (.inl (.inr (.inl (caller_region_contains_offset _ a.caller.keyValid j size))))
  have finishCode : (programAt (Crypto.HMACSHA256.FinishProfile.armFinish os fast)
      (expandProfileFinishBase base)).CodeLoaded viewed.mem := by
    apply finish_restricted_code a.caller.finishLoaded
    intro j hj
    have size : j < (profileFinishText fast os (expandProfileFinishBase base)).bytes := by
      simpa only [programAt, List.length_map, Array.length_toList, profileFinishText] using hj
    exact .inl (.inl (.inr (.inr (.inl (caller_region_contains_offset _ a.caller.finishValid j size)))))
  have room : 0 + 8 ≤ a.buffers.output.bytes := a.caller.data.outputMin
  exact {a with state := ⟨viewed, a.state.fpcr⟩, caller := {
    a.caller with
    data := {a.caller.data with
      prkBytes := encoded a.caller.data.prkBytes
      infoBytes := encoded a.caller.data.infoBytes
      lengthBytes := (finish_restricted_read64 scope m _).trans a.caller.data.lengthBytes
      scratchBytes := (finish_restricted_read64 scope m _).trans a.caller.data.scratchBytes
      outputBytes := (finish_restricted_read64 scope m _).trans a.caller.data.outputBytes }
    loaded := wrapperCode
    keyLoaded := keyCode
    finishLoaded := finishCode
    shaLoaded := shaCode
    shaRead := fun p h => ⟨(a.caller.shaRead p h).1,
      finish_restricted_canRead (.inl (.inl (.inr (.inr (.inr h))))) (a.caller.shaRead p h).2⟩
    prkRead := fun p h => ⟨(a.caller.prkRead p h).1, finish_restricted_canRead (.inl (.inr (.inl h))) (a.caller.prkRead p h).2⟩
    infoRead := fun p h => ⟨(a.caller.infoRead p h).1,
      finish_restricted_canRead (.inl (.inr (.inr (.inl h)))) (a.caller.infoRead p h).2⟩
    lengthRead := fun p h => ⟨(a.caller.lengthRead p h).1,
      finish_restricted_canRead (.inl (.inr (.inr (.inr h)))) (a.caller.lengthRead p h).2⟩
    scratchRead := fun p h => ⟨(a.caller.scratchRead p h).1, finish_restricted_canRead (.inr (.inl h)) (a.caller.scratchRead p h).2⟩
    scratchWrite := fun p h => ⟨(a.caller.scratchWrite p h).1, finish_restricted_canWrite (.inl h) (a.caller.scratchWrite p h).2⟩
    outputHeaderRead := fun p h => ⟨(a.caller.outputHeaderRead p h).1,
      finish_restricted_canRead (.inr (.inr (.inl (regionSlice_inside _ _ _ a.caller.valid.output room p h))))
        (a.caller.outputHeaderRead p h).2⟩
    outputWrite := fun p h => ⟨(a.caller.outputWrite p h).1,
      finish_restricted_canWrite (.inr (.inl h)) (a.caller.outputWrite p h).2⟩
    stackRead := fun p h => ⟨(a.caller.stackRead p h).1,
      finish_restricted_canRead (.inr (.inr (.inr h))) (a.caller.stackRead p h).2⟩
    stackWrite := fun p h => ⟨(a.caller.stackWrite p h).1,
      finish_restricted_canWrite (.inr (.inr h)) (a.caller.stackWrite p h).2⟩ } }

private theorem ProfileInvocation.view_public {fast os base} (a : ProfileInvocation fast os base) :
    a.Public a.view :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem ProfileInvocation.schedule_observed {fast os base} (a : ProfileInvocation fast os base)
    {out trace} (path : a.Path a.state trace out) (result : a.result out) (observed : ProfileObserved a trace)
    (env : BorrowEnvironment a.scope (fun _ => True)) (tick : Nat) :
    ∃ scheduled, ExpandScheduled fast os base env tick a.state.cpu trace scheduled ∧
      (∀ e ∈ trace, CallAccess a.scope (observedAccessEvent e)) ∧
      CPUProjection out.cpu = CPUProjection scheduled ∧ SameCellsOn a.scope.protected out.cpu.mem scheduled.mem := by
  obtain ⟨auxOut, auxTrace, auxPath, auxResult, auxObserved⟩ := a.view.observed
  have events := observed.same_trace auxObserved a.view_public
  have granted := finish_restricted_scoped a.scope a.state.cpu.mem
  have owned := auxPath.owned granted auxResult.live
  rw [← events] at owned
  obtain ⟨actual, executed, regs, cells⟩ := path.schedule env owned result.live a.accessible_code tick a.state.cpu
    rfl (fun _ _ => rfl)
  exact ⟨actual, executed, owned, regs, cells⟩

end Crypto.HKDFSHA256.ARM64
