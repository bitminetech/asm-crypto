import Proofs.KzgVerifyCellKzgProofBatch.TotalAdvance
import Proofs.KzgVerifyCellKzgProofBatch.X86ClearMove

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
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open EthLib.Cryptography.Bls (Fr)
open Combination (Combined)
open Crypto.BlsMillerLoop (Unchanged Stack)

structure Plan (c : Context) (l : Layout) (v : Input) (p : Prefix) (a : Values) (u s : Cpu) : Prop where
  bank : Bank l v p u s
  batch : Batch p a v
  start : Start c (area l v).base p.keys.size s
  reset : ∀ {log t}, Range c (area l v).base p.keys.size s log t → Grants c .index t

structure Access (c : Context) (q : Address) (n : Nat) (s : Cpu) : Prop where
  image : Installed c s
  rights : Grants c .setup s
  fetch : ∀ p, DataByte ⟨false,c.base + 1009#64,2⟩ p → canonical p = true ∧ c.auth.executable p
  write : ∀ i < 32*n, canonical (q + BitVec.ofNat 64 i) = true ∧ c.auth.writable (q + BitVec.ofNat 64 i)
  reset : ∀ {log t}, Range c q n s log t → Grants c .index t

variable {rom : Rom} {front body : Events} {x : Fr}

theorem direction (r : Combined c rom l v a u s front body t) :
    t.flags.df = s.flags.df := by
  have a := r.path.keeps_platform
  have b := Crypto.Kzg.G1Lincomb.X86_64.Walk.keeps_platform r.body.path
  exact (congrArg (fun x => x.2.2.2.2) b).trans (congrArg (fun x => x.2.2.2.2.2) a)

theorem plan (d : Powers.Done c l v (stack u) p x s) (r : Combined c rom l v a u s front body t)
    (b : Batch p a v) (g : Access c (area l v).base p.keys.size t) (df : s.flags.df = false) :
    Plan c l v p a u t := by
  have regs := bank d r
  have ret := r.site.returned r.body
  exact ⟨regs,b,⟨ret.1,g.image,regs.fields.1,regs.fields.2,Totals.extent regs.room b,
    ret.2.2,(direction r).trans df,g.rights,g.fetch,g.write⟩,g.reset⟩

theorem Plan.stored (d : Plan c l v p a u s) (r : Range c (area l v).base p.keys.size s log t) :
    Totals.Stored l v p a 0 (byteView (index t).mem) := by
  have b := r.bank d.batch d.bank
  have step := b.index_frame r.live
  have frame := (b.room.space.unpublished step).2.1
  exact (r.stored d.batch).keep b.room (fun q hit =>
    frame q ((Columns.usable b.room.space.valid b.room.ready 6 (by decide)).inside q hit))

theorem Plan.outside (d : Plan c l v p a u s) (r : Range c (area l v).base p.keys.size s log t)
    (q : Address) (free : ¬(stack u).full.Contains q) (away : ¬(area l v).Contains q) :
    (byteView (index t).mem).cells q = (byteView s.mem).cells q := by
  have b := r.bank d.batch d.bank
  exact (b.index_frame r.live q free).trans (r.outside d.batch b.room q away)

#print axioms direction
#print axioms plan
#print axioms Plan.stored
#print axioms Plan.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear
