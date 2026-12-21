import Proofs.KzgVerifyCellKzgProofBatch.TotalAdvance
import Proofs.KzgVerifyCellKzgProofBatch.RISCVClearMove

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
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open EthLib.Cryptography.Bls (Fr)
open Combination (Combined)
open Crypto.BlsMillerLoop (Unchanged Stack)

structure Plan (c : Context) (l : Layout) (v : Input) (p : Prefix) (a : Values) (u s : CPU) : Prop where
  bank : Bank l v p u s
  batch : Batch p a v
  start : Start c (area l v).base p.keys.size s
  loop : supply c (4*p.keys.size) (setup s)
  reset : ∀ {log t}, Range c (area l v).base p.keys.size s log t → Grants c .index t

structure Access (c : Context) (q : Address) (n : Nat) (s : CPU) : Prop where
  image : Installed c s
  rights : Grants c .setup s
  loop : supply c (4*n) (setup s)
  reset : ∀ {log t}, Range c q n s log t → Grants c .index t

variable {rom : Rom} {front body : Events} {x : Fr}

theorem plan (d : Powers.Done c l v (stack u) p x s) (r : Combined c rom l v a u s front body t)
    (b : Batch p a v) (g : Access c (area l v).base p.keys.size t) :
    Plan c l v p a u t := by
  have regs := bank d r
  have ret := r.site.returned r.body
  exact ⟨regs,b,⟨ret.1,g.image,regs.fields.1,regs.fields.2,Totals.extent regs.room b,
    g.rights⟩,g.loop,g.reset⟩

theorem Plan.stored (d : Plan c l v p a u s) (r : Range c (area l v).base p.keys.size s log t) :
    Totals.Stored l v p a 0 (index t).mem := by
  have b := r.bank d.batch d.bank
  have step := b.index_frame
  have frame := (b.room.space.unpublished step).2.1
  exact (r.stored d.batch).keep b.room (fun q hit =>
    frame q ((Columns.usable b.room.space.valid b.room.ready 6 (by decide)).inside q hit))

theorem Plan.outside (d : Plan c l v p a u s) (r : Range c (area l v).base p.keys.size s log t)
    (q : Address) (free : ¬(stack u).full.Contains q) (away : ¬(area l v).Contains q) :
    (index t).mem.cells q = s.mem.cells q := by
  have b := r.bank d.batch d.bank
  exact (b.index_frame q free).trans (r.outside d.batch b.room q away)

#print axioms plan
#print axioms Plan.stored
#print axioms Plan.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Clear
