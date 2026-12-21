import Proofs.KzgRecoverCellsAndKzgProofs.RISCVZeroStart

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Transform (Keep Log Parsed Rooted)

variable {site : Site} {c : Context} {l : Layout} {v : Input} {s t u w z : CPU}
  {ys : List CosetEvals} {xs log : Log} {q : Address}

attribute [local irreducible] setup

open Crypto.Kzg.VerifyCellKzgProofBatch.Totals (Clear)

structure Run (site : Site) (c : Context) (q : Address) (s : CPU) (xs log : Log)
    (t : CPU) : Prop where
  start : Start site c q s
  launch : Blocks.Path c s xs (setup site s)
  length : xs.length = 4
  body : Result site c q 32768 (setup site s) log t

theorem Run.path (h : Run site c q s xs log t) :
    Blocks.Path c (setup site s) log t := by
  exact h.body.path

theorem Run.image (h : Run site c q s xs log t) : Installed c t :=
  Blocks.keep h.path (Blocks.keep h.launch h.start.image)

theorem Run.cost (h : Run site c q s xs log t) :
    xs.length + log.length = 131076 := by
  rw [h.length,h.body.length]

theorem Run.effect (h : Run site c q s xs log t) :
    Keep s t ∧ t.pc = c.base + site.after ∧
    baseReg site t = q ∧ Clear q 262144 s.mem t.mem := by
  obtain ⟨keep,mem,_,_,reg,_⟩ := setup_effect site s
  refine ⟨keep.trans h.body.keep,h.body.pc,?_,?_⟩
  · have same : baseReg site t = baseReg site (setup site s) := by
      cases site
      · exact h.body.sum.1
      · exact h.body.sum.2
    exact same.trans (reg.trans h.start.dst)
  · rw [← mem]
    exact h.body.data

theorem Start.paired (h : Start site c q s) (g : Start site c q t) :
    ∃ xs log a b, Run site c q s xs log a ∧ Run site c q t xs log b := by
  have path := g.path
  have eq := h.trace g
  rw [← eq] at path
  have len : (initial site s).length = 4 := by cases site <;> rfl
  obtain ⟨log,a,b,one,two⟩ := h.cursor.paired g.cursor h.writable g.writable
  exact ⟨_,log,_,_,⟨h,h.path,len,one⟩,⟨g,path,len,two⟩⟩

#print axioms Run.path
#print axioms Run.image
#print axioms Run.cost
#print axioms Run.effect
#print axioms Start.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear
