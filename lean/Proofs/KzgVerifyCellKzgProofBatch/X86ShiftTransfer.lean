import Proofs.KzgVerifyCellKzgProofBatch.X86ShiftCopy
import Proofs.KzgVerifyCellKzgProofBatch.X86ShiftVisit

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
open Blocks (Context Installed)
open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)

open Table (Prefix)
open Crypto.Reference.KzgCellIndices (indexValue)

open Crypto.HMACSHA256.X86_64 (rangeEvents)

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {y : Values} {p : Prefix} {i : Nat}

open Crypto.BlsG1Neg (copyRegion)
open Crypto.Baseline (Address)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)

def Grant (c : Context) (s : Cpu) := s.ms = none ∧ Grants c .copy s

structure Move (c : Context) (src dst : Address) (s : Cpu) (log : Events) (t : Cpu) : Prop where
  path : Path c s log t
  count : log.length = 8
  keep : Arrays.Keep s t
  index : t.regs.get .rcx = s.regs.get .rcx
  pc : t.rip = c.base + 1291#64
  written : (byteView t.mem) = Totals.copied (byteView s.mem) src dst

variable {r d : Address} {log : Events}

structure AtCopy (c : Context) (r d : Address) (s : Cpu) : Prop where
  pc : s.rip = c.base + 1261#64
  image : Installed c s
  src : s.regs.get .rsi = r
  dst : s.regs.get .rdi = d
  valid : (copyRegion r 4).Valid
  target : (copyRegion d 4).Valid
  sep : (copyRegion r 4).Disjoint (copyRegion d 4)

theorem AtCopy.move (h : AtCopy c r d s) (g : Grant c s) :
    Move c r d s (Native.eventsFor (code .copy) s) (copied s) := by
  obtain ⟨keep,after,index,mem⟩ := copy_effect s g.1
  have path : Path c s (Native.eventsFor (code .copy) s) (copied s) := by
    unfold copied
    exact replay (c := c) .copy s h.pc h.image g.2
  refine ⟨path,rfl,keep,index,?_,?_⟩
  · rw [after,h.pc,BitVec.add_assoc]; rfl
  · rw [mem,h.src,h.dst]
    exact Crypto.BlsG1Neg.X86_64.copied_words_memory 4 s.mem r d h.valid h.target h.sep

theorem AtCopy.pair (h : AtCopy c r d s) (g : AtCopy c r d t)
    (a : Grant c s) (b : Grant c t) :
    ∃ log m n, Move c r d s log m ∧ Move c r d t log n := by
  have eq := copy_trace s t a.1 b.1 (h.pc.trans g.pc.symm) (h.src.trans g.src.symm) (h.dst.trans g.dst.symm)
  exact ⟨_,_,_,h.move a,eq.symm ▸ g.move b⟩

#print axioms AtCopy.move
#print axioms AtCopy.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
