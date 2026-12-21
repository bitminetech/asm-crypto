import Proofs.KzgVerifyCellKzgProofBatch.RISCVResetStart

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Reset
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift li add)

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Table (Prefix)
open Accumulator (area)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values}
  {s t u w : CPU} {log : Events}

def budget := 6 + 4 * 256

structure Range (c : Context) (l : Layout) (v : Input) (s : CPU) (log : Events) (t : CPU) : Prop where
  path : Path c s log t
  steps : log.length = budget
  keep : Arrays.Keep s t
  clear : Totals.Clear (area l v).base 2048 s.mem t.mem
  pc : t.pc = c.base + 876#64
  image : Installed c t
  sum : t.reg 26 = (area l v).base

attribute [local irreducible] setup

theorem Start.range (h : Start c l v p y u s)
    (r : Result c (area l v).base 256 (setup s) log t) :
    Range c l v s (observations (code .setup) s ++ log) t := by
  have path := h.path.append r.path
  obtain ⟨keep,mem,_,_,sum,_⟩ := setup_effect s
  refine ⟨path,?_,keep.trans r.keep,?_,r.pc,Blocks.keep path h.prior.image,?_⟩
  · rw [List.length_append,r.length]
    rfl
  · have cleared := r.data
    rw [mem] at cleared
    exact cleared
  · rw [r.sum,sum,h.prior.bank.work,Accumulator.base]; rfl

theorem Start.paired (h : Start c l v p y u s) (g : Start c l v p y w t) :
    ∃ log m k, Range c l v s log m ∧ Range c l v t log k := by
  have eq := setup_trace s t (h.prior.pc.trans g.prior.pc.symm)
  obtain ⟨log,m,k,first,second⟩ := h.cursor.paired g.cursor h.grants g.grants
  refine ⟨_,m,k,h.range first,?_⟩
  rw [eq]
  exact g.range second

open Crypto.BlsMillerLoop (Unchanged Stack)

theorem Range.bank (r : Range c l v s log t) (h : Clear.Bank l v p u s) : Clear.Bank l v p u t := by
  apply h.move r.keep
  have safe : Unchanged s.mem t.mem (stack u).localFrame := by
    intro q hit
    exact Accumulator.outside h.room r.clear q (fun bad => h.room.space.scratch q
      ⟨Stack.local_in h.room.space.room q hit,(Accumulator.usable h.room).inside q bad⟩)
  intro off small
  exact h.room.localWord safe off (by omega)

#print axioms Start.range
#print axioms Start.paired
#print axioms Range.bank
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Reset
