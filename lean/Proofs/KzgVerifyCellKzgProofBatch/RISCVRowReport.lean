import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowEdge

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows.Edge

open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li lift)

def report (proof : Bool) (s : CPU) := execute (code (.reject proof)) s

structure Failed (c : Context) (proof : Bool) (s : CPU) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset (.reject proof))
  image : Installed c s

variable {c : Context} {proof : Bool} {s t : CPU}

theorem Failed.effect (h : Failed c proof s) :
    let u := report proof s
    u.reg 10 = (if proof then 14 else 13) ∧
    u.pc = c.base + BitVec.ofNat 64 (Blocks.offset .restore) ∧
    u.reg 2 = s.reg 2 ∧ u.mem = s.mem := by
  cases proof <;> simp (config := {decide := true}) [report,code,execute,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance,h.pc,BitVec.add_assoc,offset,next,Blocks.offset]

theorem Failed.path (h : Failed c proof s) :
    Path c s (observations (code (.reject proof)) s) (report proof s) :=
  replay _ s h.pc h.image (by cases proof <;> exact ⟨rfl,rfl,trivial⟩)

theorem Failed.paired (h : Failed c proof s) (g : Failed c proof t) :
    ∃ log, Path c s log (report proof s) ∧ Path c t log (report proof t) ∧ log.length = 2 := by
  have pc := h.pc.trans g.pc.symm
  have eq : observations (code (.reject proof)) s = observations (code (.reject proof)) t := by
    cases proof <;> exact congrArg (fun p => [[Access.fetch p 2],[Access.fetch (p + 2) 2]]) pc
  refine ⟨_,h.path,eq.symm ▸ g.path,?_⟩
  cases proof <;> rfl

#print axioms Failed.effect
#print axioms Failed.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows.Edge
