import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMEqual

set_option autoImplicit false
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Iteration (Record record)

theorem segment_framed {base b q fixed} {r : Runtime base b q fixed} {tick x es y}
    (h : Segment r tick x es y) (fpcr : BitVec 32) :
    FramedSchedule (imageAt base) r.env modelStep (modelEnvironment r.env)
      tick ⟨x.cpu,fpcr⟩ es ⟨y.cpu,fpcr⟩ :=
  lift_schedule h.1 fpcr

theorem execution_framed {base} {a : Call base} {e : Ambient a.invocation}
    {events : Record} {out : Arm64.State} (run : specification.scheduled a e events out) :
    ∃ (before : Record) (z : Point) (site : ReturnSite),
      events = before ++ record ((Block.leave site).trace z.cpu) ∧
      Located base (.leave site) z.cpu ∧
      FramedSchedule (imageAt base) e.memory modelStep (modelEnvironment e.memory)
        before.length ⟨z.cpu,e.fpcr⟩ ((Block.leave site).trace z.cpu) ⟨out,e.fpcr⟩ := by
  change Scheduled a e events out at run
  obtain ⟨t,actual,rfl⟩ := run
  cases actual with
  | @early f z _ site _ pc closing =>
    refine ⟨f,z,site,rfl,pc,?_⟩
    simpa only [Nat.zero_add] using segment_framed closing e.fpcr
  | @full f g _ z _ site _ _ pc closing =>
    refine ⟨f ++ g,z,site,(List.append_assoc ..).symm,pc,?_⟩
    rw [List.length_append]
    simpa only [Nat.zero_add] using segment_framed closing e.fpcr

#print axioms execution_framed
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
