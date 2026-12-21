import Proofs.KzgVerifyCellKzgProofBatch.ARMChallengeEvents

set_option autoImplicit false
set_option maxRecDepth 54000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
open Blocks (Context Path)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (run_append)

variable {c : Context} {l : Layout} {v : Input} {s t u w : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}


theorem Start.aligned (h : Start c l v u p ys ps s) :
    (written s).spAligned = true ∧
    (written s).mem.canRead ((written s).sp + 72#64) 8 = true := by
  obtain ⟨ka,ma,_⟩ := h.initial
  refine ⟨?_,?_⟩
  · simpa only [State.spAligned,ka.1] using h.write.1
  · rw [ma,ka.1]
    exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ 7 _ _ h.workRead

theorem Start.permitted (h : Start c l v u p ys ps s) :
    (before s).mem.canRead ((before s).readReg64 .x0) 8 = true ∧
    (before s).mem.canRead ((before s).readReg64 .x0 + 16#64) 8 = true ∧
    (before s).mem.canWrite ((before s).readReg64 .x1) 8 = true := by
  obtain ⟨_,ma,_,r,w,_⟩ := h.arguments
  rw [ma,r,w]
  exact ⟨Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ 7 _ _ h.first,
    Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ 7 _ _ h.third,
    by simpa only [Transcript.install,Crypto.HMACSHA256.ARM64.writeWords_canWrite] using h.grant⟩

theorem Start.trace (h : Start c l v u p ys ps s) (g : Start c l v w p ys ps t)
    (sp : s.sp = t.sp) : events s = events t := by
  have pc := h.done.pc.trans g.done.pc.symm
  have work := h.input.work.trans g.input.work.symm
  obtain ⟨keep,_,lhs,req,data,_⟩ := h.arguments
  obtain ⟨keep2,_,rhs,req',data',_⟩ := g.arguments
  have next := lhs.trans ((congrArg (· + 52#64) pc).trans rhs.symm)
  have r := req.trans req'.symm
  have d := data.trans data'.symm
  have one := header_trace s t h.write g.write pc sp work
  have two := setup_trace _ _ h.aligned.1 g.aligned.1 h.aligned.2 g.aligned.2
    (h.initial.2.2.1.trans ((congrArg (· + 36#64) pc).trans g.initial.2.2.1.symm))
    (h.initial.1.1.trans (sp.trans g.initial.1.1.symm))
  have three := size_trace _ _ h.permitted.1 h.permitted.2.1 g.permitted.1 g.permitted.2.1
    h.permitted.2.2 g.permitted.2.2 next (keep.1.trans (sp.trans keep2.1.symm)) r d
  unfold before written at three
  unfold written at two
  simp only [events,ops,decodedEvents_append,run_append,one,two,three]

theorem Start.paired (h : Start c l v u p ys ps s) (g : Start c l v w p ys ps t)
    (sp : s.sp = t.sp) :
    ∃ log, Path c s log (cpu s) ∧ Path c t log (cpu t) ∧ log.length = 21 :=
  ⟨_,h.path,(h.trace g sp).symm ▸ g.path,rfl⟩

#print axioms Start.path
#print axioms Start.trace
#print axioms Start.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
