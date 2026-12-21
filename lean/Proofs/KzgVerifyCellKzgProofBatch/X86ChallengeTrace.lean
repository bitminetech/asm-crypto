import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeEvents

set_option autoImplicit false
set_option maxRecDepth 54000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open X86
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.Poly1305.X86_64 (lea_word_effect load_word_effect leaWord loadWord)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ store_effect observes)


variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}


open Crypto.Poly1305.X86_64 (execute_append)

theorem Start.trace (h : Start c l v u p ys ps s) (g : Start c l v w p ys ps t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) : events s = events t := by
  have pc := h.done.pc.trans g.done.pc.symm
  have work := h.input.work.trans g.input.work.symm
  obtain ⟨keep,_,lhs,req,data,_⟩ := h.arguments
  obtain ⟨keep2,_,rhs,req',data',_⟩ := g.arguments
  have next := lhs.trans ((congrArg (· + 87#64) pc).trans rhs.symm)
  have r := req.trans req'.symm
  have d := data.trans data'.symm
  have one := first_trace s t h.done.live g.done.live pc sp work
  have two := size_trace _ _ (keep.2.2.2.2.2.2.2.trans h.done.live)
    (keep2.2.2.2.2.2.2.2.trans g.done.live) next r d
  unfold before written at two
  unfold events ops
  rw [append,append (header ++ setup) size t,one,execute_append,execute_append,two]

theorem Start.paired (h : Start c l v u p ys ps s) (g : Start c l v w p ys ps t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ log, Path c s log (cpu s) ∧ Path c t log (cpu t) ∧ log.length = 18 :=
  ⟨_,h.path,(h.trace g sp).symm ▸ g.path,rfl⟩

#print axioms Start.path
#print axioms Start.trace
#print axioms Start.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
