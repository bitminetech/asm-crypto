import Proofs.KzgVerifyCellKzgProofBatch.X86ClearPlan

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear
open Blocks (Context Installed)
open Crypto.Baseline (Address)
open X86 Crypto.X86_64
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

variable {c : Context} {s t : Cpu} {q : Address} {n : Nat}
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open Table (Prefix Room)
open Totals (Batch area)
open Combination (word)

variable {v : Input} {l : Layout} {p : Prefix} {a : Values} {u w : Cpu} {log : Events}
open Crypto.BlsMillerLoop (Unchanged)

structure Done (c : Context) (l : Layout) (v : Input) (p : Prefix) (a : Values) (u t : Cpu) : Prop where
  pc : t.rip = c.base + 1020#64
  image : Installed c t
  bank : Bank l v p u t
  totals : Totals.Stored l v p a 0 (byteView t.mem)
  first : Rows.index t = 0
  live : t.ms = none

structure Execution (c : Context) (l : Layout) (v : Input) (p : Prefix) (a : Values) (u s : Cpu)
    (log : Events) (t : Cpu) : Prop where
  path : Path c s log t
  length : log.length = budget p.keys.size + 1
  keep : Arrays.Keep s t
  outside : ∀ q, ¬(stack u).full.Contains q → ¬(area l v).Contains q →
    (byteView t.mem).cells q = (byteView s.mem).cells q
  done : Done c l v p a u t

attribute [local irreducible] index

theorem Plan.finish (d : Plan c l v p a u s)
    (r : Range c (area l v).base p.keys.size s log t) :
    Execution c l v p a u s (log ++ Native.eventsFor (code .index) t) (index t) := by
  have step := r.index_path (d.reset r)
  obtain ⟨keep,pc,idx,_⟩ := index_effect t r.live
  have bank := (r.bank d.batch d.bank).reset r.live
  refine ⟨r.path.append step,?_,r.keep.trans keep,d.outside r,
    ?_,step.keeps_code c.text r.image,bank,d.stored r,idx,keep.2.2.2.2.2.2.2.trans r.live⟩
  · rw [List.length_append,r.length]; rfl
  · rw [pc,r.pc,BitVec.add_assoc]; rfl

theorem Plan.paired (d : Plan c l v p a u s) (e : Plan c l v p a w t)
    (same : stack u = stack w) :
    ∃ log m n, Execution c l v p a u s log m ∧ Execution c l v p a w t log n := by
  have sp := d.bank.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans e.bank.sp.symm)
  obtain ⟨log,m,n,left,right⟩ := d.start.paired e.start sp
  have eq := index_trace m n (left.pc.trans right.pc.symm)
    (left.keep.1.trans (sp.trans right.keep.1.symm))
  refine ⟨_,index m,index n,d.finish left,?_⟩
  rw [eq]
  exact e.finish right

theorem Execution.prior (h : Execution c l v p a u s log t) (i : Nat) (lt : i < 6) :
    Unchanged (byteView s.mem) (byteView t.mem) (Columns.area l v i) := by
  have r := h.done.bank.room
  have inside := Columns.usable r.space.valid r.ready i (by omega)
  exact fun q hit => h.outside q (fun bad => r.space.scratch q ⟨bad,inside.inside q hit⟩)
    (fun bad => Columns.separate r.space.valid r.ready lt (by decide) q ⟨hit,bad⟩)

#print axioms Plan.finish
#print axioms Plan.paired
#print axioms Execution.prior
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear
