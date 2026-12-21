import Proofs.KzgVerifyCellKzgProofBatch.ARMKeyCompareCode

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
open Blocks (Context Installed)
open Crypto.BlsKeyCacheFill (difference difference_zero)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)

def first (s : State) := s.readReg64 .x10
def second (s : State) := s.readReg64 .x28
def matchesKey (s : State) : Prop :=
  (readWords s.mem (first s)).bytes = (readWords s.mem (second s)).bytes

def checked (s : State) := runDecoded code s

structure Check (c : Context) (s : State) : Prop where
  pc : s.pc = c.base + 364#64
  image : Installed c s
  left : HasKey s.mem (first s)
  right : HasKey s.mem (second s)
  live : s.status = .Running

structure Result (c : Context) (s t : State) : Prop where
  hit : matchesKey s → t.pc = c.base + 488#64
  miss : ¬matchesKey s → t.pc = c.base + 456#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  key : second t = second s
  index : t.readReg64 .x27 = s.readReg64 .x27
  live : t.status = .Running

variable {c : Context} {s : State}

private theorem finish (h : Check c s) {t : State} {a b : BitVec 64}
    (k : Compared s t a b
      (difference (readWords s.mem (first s)) (readWords s.mem (second s)))
      84#64) :
    Result c s (runDecoded compareEnd t) := by
  rw [compare_end]
  have iff : t.readReg64 .x15 = 0#64 ↔ matchesKey s := by
    rw [k.diff]
    exact difference_zero _ _
  refine ⟨?_,?_,k.memory,k.stack,k.entry,k.key,k.live.trans h.live⟩
  · intro ok
    simp only [State.setPC,if_pos (iff.mpr ok),k.pc,h.pc,BitVec.add_assoc]
    rfl
  · intro bad
    simp only [State.setPC,if_neg (mt iff.mp bad),k.pc,h.pc,BitVec.add_assoc]
    rfl

theorem Check.result (h : Check c s) : Result c s (checked s) := by
  rw [checked,code,run_append]
  exact finish h (compare_all s h.left h.right)

#print axioms Check.result
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
