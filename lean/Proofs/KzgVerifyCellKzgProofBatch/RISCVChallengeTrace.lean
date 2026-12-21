import Proofs.KzgVerifyCellKzgProofBatch.RISCVChallengeEffect

set_option autoImplicit false
set_option maxRecDepth 54000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
open Blocks (Context Path)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsXmd.RISCV64 (lift add ins)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.Poly1305.RISCV64 (flow_fragment PublicFlow observations observations_append execute_append)

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

def events (s : CPU) := observations ops s

theorem Start.path (h : Start c l v u p ys ps s) : Path c s (events s) (cpu s) :=
  replay h.done h.access

theorem Start.trace (h : Start c l v u p ys ps s) (g : Start c l v w p ys ps t)
    (sp : s.reg 2 = t.reg 2) : events s = events t := by
  have pc := h.done.pc.trans g.done.pc.symm
  have work := h.input.work.trans g.input.work.symm
  obtain ⟨_,_,lhs,req,data,_⟩ := h.arguments
  obtain ⟨_,_,rhs,req',data',_⟩ := g.arguments
  have next := lhs.trans ((congrArg (· + 58#64) pc).trans rhs.symm)
  have r := req.trans req'.symm
  have d := data.trans data'.symm
  let load : List Op := [lift (.lui 5 274432),add 5 5 40,ins (.add 26 22 5)]
  have decomp : header ++ setup = load ++ (header.drop 3 ++ setup) := rfl
  have init := (flow_fragment (ops := load) (before := [2,22]) (after := [2]) (by decide +kernel)
    (s := s) (t := t) ⟨pc,by
      intro i mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact sp
      · exact work⟩)
  have firstPart : PublicFlow [2,26] (execute load s) (execute load t) := by
    refine ⟨init.2.pc,?_⟩
    intro i mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact init.2.regs _ (by simp)
    · simp (config := {decide := true}) [CPU.reg] at work
      simp (config := {decide := true}) [load,execute,lift,ins,add,Op.step,
        Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
        Instruction.step,CPU.reg,CPU.advance,CPU.put,work]
  have lastPart : PublicFlow [10,11] (before s) (before t) := by
    refine ⟨next,?_⟩
    intro i mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact r
    · exact d
  have first := (flow_fragment (ops := header.drop 3 ++ setup) (before := [2,26])
    (after := []) (by decide +kernel) firstPart).1
  have last := (flow_fragment (ops := size) (before := [10,11])
    (after := []) (by decide +kernel) lastPart).1
  unfold before written at last
  unfold events ops
  rw [observations_append,observations_append _ size t,execute_append,execute_append _ _ t,last]
  rw [decomp,observations_append,observations_append load _ t,init.1,first]

theorem Start.paired (h : Start c l v u p ys ps s) (g : Start c l v w p ys ps t)
    (sp : s.reg 2 = t.reg 2) :
    ∃ log, Path c s log (cpu s) ∧ Path c t log (cpu t) ∧ log.length = 27 :=
  ⟨_,h.path,(h.trace g sp).symm ▸ g.path,rfl⟩

#print axioms Start.path
#print axioms Start.trace
#print axioms Start.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
