import Proofs.KzgVerifyCellKzgProofBatch.ARMClearStart

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {s t : State} {q : Address} {n : Nat}
open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open Table (Prefix Room)
open Totals (Batch area)
open Combination (word)

variable {v : Input} {l : Layout} {p : Prefix} {a : Values} {u w : State} {log : Events}

def budget (n : Nat) := 4 + 3*(4*n)

structure Range (c : Context) (q : Address) (n : Nat) (s : State) (log : Events) (t : State) : Prop where
  path : Path c s log t
  length : log.length = budget n
  keep : Arrays.Keep s t
  clear : Totals.Clear q (32*n) s.mem t.mem
  pc : t.pc = c.base + 864#64
  image : Installed c t
  live : t.status = .Running

attribute [local irreducible] setup index

theorem Start.range (h : Start c q n s) (r : Result c q (4*n) (setup s) log t) :
    Range c q n s (decodedEvents (code .setup) s ++ log) t := by
  have path := h.path.append r.path
  refine ⟨path,?_,h.effect.1.trans r.keep,?_,r.pc,Blocks.keep path h.image,r.live⟩
  · rw [List.length_append,r.length]
    rfl
  · have mem := r.data
    rw [h.effect.2,show 8*(4*n) = 32*n by omega] at mem
    exact mem

theorem Start.paired (h : Start c q n s) (g : Start c q n t)
    (sp : s.sp = t.sp) (a : supply c (4*n) (setup s)) (b : supply c (4*n) (setup t)) :
    ∃ log m k, Range c q n s log m ∧ Range c q n t log k := by
  have eq := setup_trace s t h.read g.read (h.pc.trans g.pc.symm) sp (h.count.trans g.count.symm)
  obtain ⟨log,m,k,first,second⟩ := h.cursor.paired g.cursor a b
    (h.effect.1.1.trans (sp.trans g.effect.1.1.symm))
  refine ⟨_,m,k,h.range first,?_⟩
  rw [eq]
  exact g.range second

theorem Range.stored (r : Range c (area l v).base p.keys.size s log t)
    (b : Batch p a v) : Totals.Stored l v p a 0 t.mem :=
  Totals.start b r.clear.zero

theorem Range.outside (r : Range c (area l v).base p.keys.size s log t)
    (b : Batch p a v) (room : Room l v (stack u)) (addr : Address) (miss : ¬(area l v).Contains addr) :
    t.mem.cells addr = s.mem.cells addr :=
  r.clear.outside room b addr miss

theorem Range.index_path (r : Range c q n s log t) :
    Path c t (decodedEvents (code .index) t) (index t) := by
  have live := (index_effect t).1.2.2.2.2.2.2.2.2.2.trans r.live
  unfold index at live ⊢
  exact replay .index _ r.pc r.image live

#print axioms Start.range
#print axioms Start.paired
#print axioms Range.stored
#print axioms Range.outside
#print axioms Range.index_path
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Clear
