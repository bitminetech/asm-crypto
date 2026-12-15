import Proofs.BlsEthAggregatePubkeys.Agreement
import Proofs.BlsG1Compress.ARMEqual

namespace Crypto.BlsEthAggregatePubkeys.ARM64

open Crypto.BlsG1Compress.ARM64
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_mem view_sp restore_linked_path)
set_option maxRecDepth 22000
set_option maxHeartbeats 5500000

private theorem point_view (sc : BorrowScope) (s : State) : point (view sc s) = point s := by
  simp only [point,input,view_reg,view_mem,field_words_view]

theorem full_compression {base : Address} (c : Caller base)
    {s : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) (clip c).cpu events s)
    (result : SerialResult base (clip c).cpu s) :
    ∃ out, LinkedExecution (imageAt base) c.cpu events out ∧ SerialResult base c.cpu out := by
  let sc := scope base c.cpu
  have start : (clip c).cpu = view sc c.cpu := rfl
  obtain ⟨out, full, endpoint, frameOK⟩ := restore_linked_path path c.cpu start
  have entryProjection : CPUProjection (clip c).cpu = CPUProjection c.cpu := by rw [start]; rfl
  have endProjection : CPUProjection s = CPUProjection out := by rw [endpoint]; rfl
  have abi := modeled_abi_of_projection c.cpu (clip c).cpu s out entryProjection endProjection result.abi
  have status : s.readReg64 .x0 = out.readReg64 .x0 := by
    simpa only [projection_read64] using congrArg (fun state : State => state.readReg64 .x0) endProjection
  refine ⟨out,full,?_,status.symm.trans result.status,?_,abi,?_,?_⟩
  · simpa only [start,endpoint,output,view_reg,view_mem,field_words_view,point_view] using result.value
  · exact (congrArg State.pc endProjection).symm.trans result.returns
  · exact (congrArg State.status endProjection).symm.trans result.live
  · intro p a b
    exact frameOK p (by rintro (h | h); exact b h; exact a h)

theorem compression_pair {base : Address} (a b : Caller base) (same : SamePublic a.cpu b.cpu) :
    ∃ x y events, events.length ≤ 1087 + Crypto.BlsG1Affine.ARM64.instructionBound ∧
      LinkedExecution (imageAt base) a.cpu events x ∧ LinkedExecution (imageAt base) b.cpu events y ∧
      SerialResult base a.cpu x ∧ SerialResult base b.cpu y := by
  obtain ⟨_,_,e,h,p,q,r,t⟩ := completed_pair (clip a) (clip b)
    ⟨same.stack,same.input,same.output,same.returnAddress⟩
  obtain ⟨x,xp,xr⟩ := full_compression a p r
  obtain ⟨y,yp,yr⟩ := full_compression b q t
  exact ⟨x,y,e,h,xp,yp,xr,yr⟩

end Crypto.BlsEthAggregatePubkeys.ARM64
