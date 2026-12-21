import Proofs.KzgVerifyCellKzgProofBatch.RISCVClearPlan

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift li add)

variable {c : Context} {s t : CPU} {q : Address} {n : Nat}
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Table (Prefix Room)
open Totals (Batch area)
open Combination (word)

variable {v : Input} {l : Layout} {p : Prefix} {a : Values} {u w : CPU} {log : Events}
open Crypto.BlsMillerLoop (Unchanged)

structure Done (c : Context) (l : Layout) (v : Input) (p : Prefix) (a : Values) (u t : CPU) : Prop where
  pc : t.pc = c.base + 668#64
  image : Installed c t
  bank : Bank l v p u t
  totals : Totals.Stored l v p a 0 t.mem
  first : t.reg 25 = 0

structure Execution (c : Context) (l : Layout) (v : Input) (p : Prefix) (a : Values) (u s : CPU)
    (log : Events) (t : CPU) : Prop where
  path : Path c s log t
  length : log.length = budget p.keys.size + 1
  keep : Arrays.Keep s t
  outside : ∀ q, ¬(stack u).full.Contains q → ¬(area l v).Contains q →
    t.mem.cells q = s.mem.cells q
  done : Done c l v p a u t

attribute [local irreducible] index

theorem Plan.finish (d : Plan c l v p a u s)
    (r : Range c (area l v).base p.keys.size s log t) :
    Execution c l v p a u s (log ++ observations (code .index) t) (index t) := by
  have step := r.index_path (d.reset r)
  obtain ⟨keep,pc,idx,_⟩ := index_effect t
  have bank := (r.bank d.batch d.bank).reset
  refine ⟨r.path.append step,?_,r.keep.trans keep,d.outside r,
    ?_,Blocks.keep step r.image,bank,d.stored r,idx⟩
  · rw [List.length_append,r.length]; rfl
  · rw [pc,r.pc,BitVec.add_assoc]; rfl

theorem Plan.paired (d : Plan c l v p a u s) (e : Plan c l v p a w t)
    (same : stack u = stack w) :
    ∃ log m n, Execution c l v p a u s log m ∧ Execution c l v p a w t log n := by
  have sp := d.bank.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans e.bank.sp.symm)
  obtain ⟨log,m,n,left,right⟩ := d.start.paired e.start sp d.loop e.loop
  have eq := index_trace m n (left.pc.trans right.pc.symm)
  refine ⟨_,index m,index n,d.finish left,?_⟩
  rw [eq]
  exact e.finish right

theorem Execution.prior (h : Execution c l v p a u s log t) (i : Nat) (lt : i < 6) :
    Unchanged s.mem t.mem (Columns.area l v i) := by
  have r := h.done.bank.room
  have inside := Columns.usable r.space.valid r.ready i (by omega)
  exact fun q hit => h.outside q (fun bad => r.space.scratch q ⟨bad,inside.inside q hit⟩)
    (fun bad => Columns.separate r.space.valid r.ready lt (by decide) q ⟨hit,bad⟩)

#print axioms Plan.finish
#print axioms Plan.paired
#print axioms Execution.prior
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Clear
