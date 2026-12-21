import Proofs.KzgRecoverCellsAndKzgProofs.X86ZeroStart

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Clear
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Transform (Keep Log Parsed Rooted)
open Crypto.X86_64 (byteView DataByte)

variable {site : Site} {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu}
  {ys : List CosetEvals} {xs log : Log} {q : Address}

attribute [local irreducible] setup

open Crypto.Kzg.VerifyCellKzgProofBatch.Totals (Clear)

structure Run (site : Site) (c : Context) (q : Address) (s : Cpu) (xs log : Log)
    (t : Cpu) : Prop where
  start : Start site c q s
  launch : Blocks.Path c s xs (setup site s)
  length : xs.length = 3
  trace : log = events site c q 262144
  body : Result site c q 262144 (setup site s) t

theorem Run.path (h : Run site c q s xs log t) :
    Path c (setup site s) log t := by
  rw [h.trace]
  exact h.body.path

theorem Run.image (h : Run site c q s xs log t) : Installed c t :=
  h.path.keeps_code c.text (Blocks.keep h.launch h.start.image)

theorem Run.cost (h : Run site c q s xs log t) :
    xs.length + log.length = 262148 := by
  rw [h.length,h.trace,Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Clear.length]

theorem Run.effect (h : Run site c q s xs log t) :
    Keep s t ∧ t.rip = c.base + site.after ∧
    t.flags.df = false ∧ Clear q 262144 (byteView s.mem) (byteView t.mem) := by
  obtain ⟨keep,mem,_⟩ := setup_effect site s h.start.live
  refine ⟨keep.trans h.body.keep,h.body.pc,h.body.df,?_⟩
  · rw [← mem]
    exact h.body.data

theorem Start.paired (h : Start site c q s) (g : Start site c q t) :
    ∃ xs log a b, Run site c q s xs log a ∧ Run site c q t xs log b := by
  have path := g.path
  have eq := h.trace g
  rw [← eq] at path
  have len : (initial site s).length = 3 := by cases site <;> rfl
  obtain ⟨a,b,one,two,_⟩ := h.cursor.paired g.cursor
  exact ⟨_,events site c q 262144,_,_,⟨h,h.path,len,rfl,one⟩,⟨g,path,len,rfl,two⟩⟩

#print axioms Run.path
#print axioms Run.image
#print axioms Run.cost
#print axioms Run.effect
#print axioms Start.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Clear
