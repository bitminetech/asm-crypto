import Proofs.KzgVerifyCellKzgProofBatch.RISCVKeyCompareCode

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search
open Blocks (Context Installed)
open Crypto.BlsKeyCacheFill (difference difference_zero)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.RISCV64 (CPU)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def first (s : CPU) := s.reg 15#5
def second (s : CPU) := s.reg 26#5
def matchesKey (s : CPU) : Prop :=
  (readWords s.mem (first s)).bytes = (readWords s.mem (second s)).bytes

def checked (s : CPU) := execute compareEnd (comparison s)

structure Check (c : Context) (s : CPU) : Prop where
  pc : s.pc = c.base + 270#64
  image : Installed c s

structure Result (c : Context) (s t : CPU) : Prop where
  hit : matchesKey s → t.pc = c.base + 334#64
  miss : ¬matchesKey s → t.pc = c.base + 308#64
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  key : second t = second s
  index : t.reg 25#5 = s.reg 25#5

variable {c : Context} {s : CPU}

private theorem finish (h : Check c s) {t : CPU} {a b : BitVec 64}
    (k : Compared s t a b
      (difference (readWords s.mem (first s)) (readWords s.mem (second s)))
      0#64 (s.pc + 34#64)) :
    Result c s (execute compareEnd t) := by
  rw [compare_end]
  have iff : t.reg 5#5 = 0#64 ↔ matchesKey s := by
    rw [k.diff]
    exact difference_zero _ _
  refine ⟨?_,?_,k.memory,k.stack,k.entry,k.key⟩
  · intro ok
    simp only [if_pos (iff.mpr ok),k.atPC,h.pc,BitVec.add_assoc]
    rfl
  · intro bad
    simp only [if_neg (mt iff.mp bad),k.atPC,h.pc,BitVec.add_assoc]
    rfl

theorem Check.result (h : Check c s) : Result c s (checked s) := by
  unfold checked
  exact finish h (compare_all s)

#print axioms Check.result
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search
