import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationSite

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open VerifyBlobKzgProofBatch.ARM64.LinearArgs (Store store arrange prepared)
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

variable {c : Context} {k : Linear} {s t : State} {v : Input} {l : Layout} {a : Values}

open Crypto.Kzg.G1Lincomb.ARM64 (Rom Events)
open Linear (Header)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)

variable {rom : Rom} {u w : State} {z : Header} {log : Events}
    {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

attribute [local irreducible] args

theorem Site.returned (j : Site c rom k l v a z u s) (h : Child.Run j.child log t) :
    t.pc = CellRoutine.link 4 (call k) c.base ∧ t.sp = s.sp ∧ t.status = .Running := by
  obtain ⟨atStack,_,link⟩ := j.setup.launched
  have ret := h.returned
  refine ⟨ret.pc.trans link,?_,ret.live⟩
  exact ret.stack.trans (atStack.trans j.setup.sp.symm)

private theorem call_regs (k : Linear) (c : Context) (m : State) :
    Arrays.Keep m (Calls.entered (call k) c.base m) := by
  simp (config := {decide := true}) [Calls.entered,Arrays.Keep,State.writeReg64,State.readReg64,
    State.setPC,RegFile.read,RegFile.write]

theorem Site.saved (j : Site c rom k l v a z u s) (h : Child.Run j.child log t) :
    Arrays.Keep s t := by
  have ret := h.returned
  have prior := (effect k s j.setup.start.read j.setup.start.write).1
  refine prior.trans ((call_regs k c (args k s)).trans ?_)
  exact ⟨ret.stack,ret.saved 2,ret.saved 3,ret.saved 4,ret.saved 5,
    ret.saved 6,ret.saved 7,ret.saved 8,ret.saved 9,
    ret.live.trans (prior.2.2.2.2.2.2.2.2.2.trans j.setup.start.live).symm⟩

#print axioms Site.returned
#print axioms Site.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
