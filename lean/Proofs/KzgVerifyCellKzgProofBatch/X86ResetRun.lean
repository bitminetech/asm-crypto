import Proofs.KzgVerifyCellKzgProofBatch.X86ResetIndex

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Reset
open Blocks (Context Installed)
open Crypto.Baseline (Address)
open X86 Crypto.X86_64
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)
open private zero_rax from Proofs.KzgVerifyCellKzgProofBatch.X86KeyCompare

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open Table (Prefix)
open Accumulator (area)
open Clear (Path)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values}
  {s t u w : Cpu} {log : Events}

open Clear (index index_effect index_trace)
open EthLib.Cryptography.Bls (Fr)
open Crypto.BlsMillerLoop (Unchanged)

structure Plan (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values) (u s : Cpu) : Prop where
  start : Start c l v p y u s
  reset : ∀ {log t}, Range c l v s log t → Grants c .index t

structure Done (c : Context) (l : Layout) (v : Input) (p : Prefix) (u t : Cpu) : Prop where
  pc : t.rip = c.base + 1322#64
  image : Installed c t
  bank : Clear.Bank l v p u t
  zero : ∀ i < 64, BatchInverse.residue (byteView t.mem) (Accumulator.cell l v i).base =
    FrInverse.encodeValue (0 : Fr)
  first : Rows.index t = 0
  live : t.ms = none

structure Execution (c : Context) (l : Layout) (v : Input) (p : Prefix) (u s : Cpu)
    (log : Events) (t : Cpu) : Prop where
  path : Path c s log t
  length : log.length = budget + 1
  keep : Arrays.Keep s t
  outside : ∀ q, ¬(stack u).full.Contains q → ¬(area l v).Contains q →
    (byteView t.mem).cells q = (byteView s.mem).cells q
  done : Done c l v p u t

attribute [local irreducible] index

theorem Plan.finish (d : Plan c l v p y u s) (r : Range c l v s log t) :
    Execution c l v p u s (log ++ Native.eventsFor (code .index) t) (index t) := by
  have step := r.index_path (d.reset r)
  obtain ⟨keep,pc,idx,_⟩ := index_effect t r.live
  have bank := r.bank d.start.prior.bank
  refine ⟨r.path.append step,?_,r.keep.trans keep,r.outside bank,
    ?_,step.keeps_code c.text r.image,bank.reset r.live,r.zero bank,idx,keep.2.2.2.2.2.2.2.trans r.live⟩
  · rw [List.length_append,r.steps]; rfl
  · rw [pc,r.pc,BitVec.add_assoc]; rfl

theorem Plan.paired (d : Plan c l v p y u s) (e : Plan c l v p y w t)
    (same : stack u = stack w) :
    ∃ log m n, Execution c l v p u s log m ∧ Execution c l v p w t log n := by
  have sp := d.start.prior.bank.sp.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans
    e.start.prior.bank.sp.symm)
  obtain ⟨log,m,n,left,right⟩ := d.start.paired e.start
  have eq := index_trace m n (left.pc.trans right.pc.symm)
    (left.keep.1.trans (sp.trans right.keep.1.symm))
  refine ⟨_,index m,index n,d.finish left,?_⟩
  change Native.eventsFor (code .index) m = Native.eventsFor (code .index) n at eq
  rw [eq]
  exact e.finish right

theorem Execution.column (h : Execution c l v p u s log t) (i : Nat) (lt : i < 11) :
    Unchanged (byteView s.mem) (byteView t.mem) (Columns.area l v i) := by
  have r := h.done.bank.room
  have inside := Columns.usable r.space.valid r.ready i lt
  exact fun q hit => h.outside q (fun bad => r.space.scratch q ⟨bad,inside.inside q hit⟩)
    (fun bad => Accumulator.column r lt q ⟨bad,hit⟩)

theorem Execution.point (h : Execution c l v p u s log t) (k : Linear) :
    Unchanged (byteView s.mem) (byteView t.mem) (Linear.output k l v) := by
  have r := h.done.bank.room
  exact fun q hit => h.outside q
    (fun bad => r.space.scratch q ⟨bad,(Linear.output_info k r).inside q hit⟩)
    (fun bad => Accumulator.point r k q ⟨bad,hit⟩)

#print axioms Plan.finish
#print axioms Plan.paired
#print axioms Execution.column
#print axioms Execution.point
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Reset
