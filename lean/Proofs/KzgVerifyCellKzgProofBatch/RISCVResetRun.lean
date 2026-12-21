import Proofs.KzgVerifyCellKzgProofBatch.RISCVResetIndex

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

open Clear (index index_effect index_trace)
open EthLib.Cryptography.Bls (Fr)
open Crypto.BlsMillerLoop (Unchanged)

structure Plan (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values) (u s : CPU) : Prop where
  start : Start c l v p y u s
  reset : ∀ {log t}, Range c l v s log t → Grants c .index t

structure Done (c : Context) (l : Layout) (v : Input) (p : Prefix) (u t : CPU) : Prop where
  pc : t.pc = c.base + 878#64
  image : Installed c t
  bank : Clear.Bank l v p u t
  zero : ∀ i < 64, BatchInverse.residue t.mem (Accumulator.cell l v i).base =
    FrInverse.encodeValue (0 : Fr)
  first : t.reg 25 = 0
  sum : t.reg 26 = (area l v).base

structure Execution (c : Context) (l : Layout) (v : Input) (p : Prefix) (u s : CPU)
    (log : Events) (t : CPU) : Prop where
  path : Path c s log t
  length : log.length = budget + 1
  keep : Arrays.Keep s t
  outside : ∀ q, ¬(stack u).full.Contains q → ¬(area l v).Contains q →
    t.mem.cells q = s.mem.cells q
  done : Done c l v p u t

attribute [local irreducible] index

theorem Plan.finish (d : Plan c l v p y u s) (r : Range c l v s log t) :
    Execution c l v p u s (log ++ observations (code .index) t) (index t) := by
  have step := r.index_path (d.reset r)
  obtain ⟨keep,pc,idx,_⟩ := index_effect t
  have bank := r.bank d.start.prior.bank
  refine ⟨r.path.append step,?_,r.keep.trans keep,r.outside bank,
    ?_,Blocks.keep step r.image,bank.reset,r.zero bank,idx,r.sum_index⟩
  · rw [List.length_append,r.steps]; rfl
  · rw [pc,r.pc,BitVec.add_assoc]; rfl

theorem Plan.paired (d : Plan c l v p y u s) (e : Plan c l v p y w t) :
    ∃ log m n, Execution c l v p u s log m ∧ Execution c l v p w t log n := by
  obtain ⟨log,m,n,left,right⟩ := d.start.paired e.start
  have eq := index_trace m n (left.pc.trans right.pc.symm)
  refine ⟨_,index m,index n,d.finish left,?_⟩
  change observations (code .index) m = observations (code .index) n at eq
  rw [eq]
  exact e.finish right

theorem Execution.column (h : Execution c l v p u s log t) (i : Nat) (lt : i < 11) :
    Unchanged s.mem t.mem (Columns.area l v i) := by
  have r := h.done.bank.room
  have inside := Columns.usable r.space.valid r.ready i lt
  exact fun q hit => h.outside q (fun bad => r.space.scratch q ⟨bad,inside.inside q hit⟩)
    (fun bad => Accumulator.column r lt q ⟨bad,hit⟩)

theorem Execution.point (h : Execution c l v p u s log t) (k : Linear) :
    Unchanged s.mem t.mem (Linear.output k l v) := by
  have r := h.done.bank.room
  exact fun q hit => h.outside q
    (fun bad => r.space.scratch q ⟨bad,(Linear.output_info k r).inside q hit⟩)
    (fun bad => Accumulator.point r k q ⟨bad,hit⟩)

#print axioms Plan.finish
#print axioms Plan.paired
#print axioms Execution.column
#print axioms Execution.point
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Reset
