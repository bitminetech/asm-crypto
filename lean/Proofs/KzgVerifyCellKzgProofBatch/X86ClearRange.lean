import Proofs.KzgVerifyCellKzgProofBatch.X86ClearStart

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

def budget (n : Nat) := 4 + (32*n+1)

structure Range (c : Context) (q : Address) (n : Nat) (s : Cpu) (log : Events) (t : Cpu) : Prop where
  path : Path c s log t
  length : log.length = budget n
  keep : Arrays.Keep s t
  clear : Totals.Clear q (32*n) (byteView s.mem) (byteView t.mem)
  pc : t.rip = c.base + 1011#64
  image : Installed c t
  live : t.ms = none

attribute [local irreducible] setup index

theorem Start.range (h : Start c q n s) (r : Result c q (32*n) (setup s) t) :
    Range c q n s (Native.eventsFor (code .setup) s ++ events c q (32*n)) t := by
  have path := h.path.append r.path
  refine ⟨path,?_,h.effect.1.trans r.keep,?_,r.pc,path.keeps_code c.text h.image,r.live⟩
  · rw [List.length_append,length]
    rfl
  · have mem := r.data
    rw [h.effect.2] at mem
    exact mem

theorem Start.paired (h : Start c q n s) (g : Start c q n t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ log m k, Range c q n s log m ∧ Range c q n t log k := by
  have eq := setup_trace s t h.live g.live (h.pc.trans g.pc.symm) sp
  obtain ⟨m,k,first,second,_⟩ := h.cursor.paired g.cursor
  refine ⟨_,m,k,h.range first,?_⟩
  rw [eq]
  exact g.range second

theorem Range.stored (r : Range c (area l v).base p.keys.size s log t)
    (b : Batch p a v) : Totals.Stored l v p a 0 (byteView t.mem) :=
  Totals.start b r.clear.zero

theorem Range.outside (r : Range c (area l v).base p.keys.size s log t)
    (b : Batch p a v) (room : Room l v (stack u)) (addr : Address) (miss : ¬(area l v).Contains addr) :
    (byteView t.mem).cells addr = (byteView s.mem).cells addr :=
  r.clear.outside room b addr miss

theorem Range.index_path (r : Range c q n s log t) (g : Grants c .index t) :
    Path c t (Native.eventsFor (code .index) t) (index t) := by
  unfold index
  exact lift (blocks_replay .index _ r.pc r.image g)

#print axioms Start.range
#print axioms Start.paired
#print axioms Range.stored
#print axioms Range.outside
#print axioms Range.index_path
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear
