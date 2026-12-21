import Proofs.KzgVerifyCellKzgProofBatch.RISCVShiftWords
import Proofs.KzgVerifyCellKzgProofBatch.RISCVShiftVisit

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Shift
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (execute Op)

open Table (Prefix)
open Crypto.Reference.KzgCellIndices (indexValue)

open Crypto.Poly1305.RISCV64 (observations)

variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {y : Values} {p : Prefix} {i : Nat}

open Crypto.BlsG1Neg (copyRegion)
open Crypto.Baseline (Address)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)

def Grant (c : Context) (s : CPU) := Copy.supply c 4 s

structure Move (c : Context) (src dst : Address) (s : CPU) (log : Events) (t : CPU) : Prop where
  path : Path c s log t
  count : log.length = 24
  keep : Arrays.Keep s t
  index : t.reg 25 = s.reg 25
  pc : t.pc = c.base + 844#64
  written : t.mem = Totals.copied s.mem src dst

variable {r d : Address} {log : Events}

structure AtCopy (c : Context) (r d : Address) (s : CPU) : Prop where
  pc : s.pc = c.base + 828#64
  image : Installed c s
  src : s.reg 14 = r
  dst : s.reg 13 = d
  size : s.reg 15 = 32#64
  valid : (copyRegion r 4).Valid
  target : (copyRegion d 4).Valid
  sep : (copyRegion r 4).Disjoint (copyRegion d 4)

theorem AtCopy.cursor (h : AtCopy c r d s) : Copy.Cursor c r d 4 s :=
  ⟨h.pc,h.image,h.src,h.dst,by rw [h.size]; rfl⟩

theorem AtCopy.move (h : AtCopy c r d s) (pass : Copy.Result c r d 4 s log t) :
    Move c r d s log t := by
  refine ⟨pass.path,pass.length,pass.keep,pass.index,pass.pc,?_⟩
  rw [pass.data]
  exact Crypto.BlsG1Neg.copied_words_memory 4 s.mem r d h.valid h.target h.sep

theorem AtCopy.pair (h : AtCopy c r d s) (g : AtCopy c r d t)
    (a : Grant c s) (b : Grant c t) :
    ∃ log m n, Move c r d s log m ∧ Move c r d t log n := by
  obtain ⟨log,m,n,left,right⟩ := h.cursor.paired g.cursor a b
  exact ⟨log,m,n,h.move left,g.move right⟩

#print axioms AtCopy.move
#print axioms AtCopy.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Shift
