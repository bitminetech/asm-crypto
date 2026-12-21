import Proofs.KzgVerifyCellKzgProofBatch.ARMShiftWords
import Proofs.KzgVerifyCellKzgProofBatch.ARMShiftVisit

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported

open Table (Prefix)
open Crypto.Reference.KzgCellIndices (indexValue)

open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {u w s t : State} {y : Values} {p : Prefix} {i : Nat}

open Crypto.BlsG1Neg (copyRegion)
open Crypto.Baseline (Address)
open Crypto.Kzg.G1Lincomb.ARM64 (Events)

def Grant (_c : Context) (s : State) := CopyAccess s ∧ s.status = .Running

structure Move (c : Context) (src dst : Address) (s : State) (log : Events) (t : State) : Prop where
  path : Path c s log t
  count : log.length = 4
  keep : Arrays.Keep s t
  index : t.readReg64 .x27 = s.readReg64 .x27
  pc : t.pc = c.base + 1088#64
  written : t.mem = Totals.copied s.mem src dst

variable {r d : Address} {log : Events}

structure AtCopy (c : Context) (r d : Address) (s : State) : Prop where
  pc : s.pc = c.base + 1072#64
  image : Installed c s
  src : s.readReg64 .x11 = r
  dst : s.readReg64 .x12 = d
  valid : (copyRegion r 4).Valid
  target : (copyRegion d 4).Valid
  sep : (copyRegion r 4).Disjoint (copyRegion d 4)

theorem AtCopy.move (h : AtCopy c r d s) (g : Grant c s) :
    Move c r d s (decodedEvents (code .copy) s) (copied s) := by
  obtain ⟨keep,after,index,mem⟩ := copy_effect s g.1
  have path : Path c s (decodedEvents (code .copy) s) (copied s) := by
    unfold copied
    exact replay (c := c) .copy s h.pc h.image (by unfold copied at keep; exact keep.2.2.2.2.2.2.2.2.2.trans g.2)
  refine ⟨path,rfl,keep,index,?_,?_⟩
  · rw [after,h.pc,BitVec.add_assoc]; rfl
  · rw [mem,h.src,h.dst]
    exact both_eq s.mem r d h.valid h.target h.sep

theorem AtCopy.pair (h : AtCopy c r d s) (g : AtCopy c r d t)
    (a : Grant c s) (b : Grant c t) (sp : s.sp = t.sp) :
    ∃ log m n, Move c r d s log m ∧ Move c r d t log n := by
  have eq := copy_trace s t a.1 b.1 (h.pc.trans g.pc.symm) sp (h.src.trans g.src.symm) (h.dst.trans g.dst.symm)
  exact ⟨_,_,_,h.move a,eq.symm ▸ g.move b⟩

#print axioms AtCopy.move
#print axioms AtCopy.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
