import Proofs.KzgVerifyCellKzgProofBatch.Frame
import Proofs.KzgBatchImages.Workspace

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3500000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Columns

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.Kzg.VerifyBlobKzgProofBatch.StackSlots (same other Preserved)
open BatchImages.Workspace (cellData cellMsm msm slot Usable)

/-- In stack order, the two index arrays, two G1 arrays, cell evaluations,
four scalar arrays, challenge data and linear combination workspace. -/
def bytes (n : Nat) : Nat → Nat
  | 0 | 1 => 8*n
  | 2 | 3 => 144*n
  | 4 => 2048*n
  | 5 | 6 | 7 | 8 => 32*n
  | 9 => 112 + 2160*n
  | _ => msm (max n 64)

def offset (n : Nat) : Nat → Nat
  | 0 => 278528
  | i+1 => offset n i + bytes n i

theorem challenge (n : Nat) : offset n 9 = cellData n := by
  simp only [offset,bytes,cellData]
  omega

theorem scratch (n : Nat) : offset n 10 = cellMsm n := by
  rw [offset,challenge]
  rfl

def area (l : Layout) (v : Input) (i : Nat) : Region :=
  slot (l.scratch v) (offset v.commitments.size i) (bytes v.commitments.size i)

theorem usable {l : Layout} {v : Input} (h : l.Valid v) (ok : Ready v)
    (i : Nat) (lt : i < 11) :
    Usable (l.scratch v) (offset v.commitments.size i) (bytes v.commitments.size i) := by
  have space : BatchImages.Workspace.Ready (l.scratch v) v.capacity v.commitments.size :=
    ⟨h.storage,h.workAligned,Nat.le_refl _,ok.space⟩
  have bound := space.space
  apply space.usable
  all_goals
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp only [offset,bytes,msm] <;> omega
    | _+11 => omega

theorem separate {l : Layout} {v : Input} (h : l.Valid v) (ok : Ready v)
    {i j : Nat} (lt : i < j) (last : j < 11) : (area l v i).Disjoint (area l v j) := by
  have space : BatchImages.Workspace.Ready (l.scratch v) v.capacity v.commitments.size :=
    ⟨h.storage,h.workAligned,Nat.le_refl _,ok.space⟩
  apply space.separate
  · have mono : ∀ k m, k ≤ m → offset v.commitments.size k ≤ offset v.commitments.size m := by
      intro k m le
      induction le with
      | refl => exact Nat.le_refl _
      | step _ ih => rw [offset]; omega
    exact mono (i+1) j lt
  · have bound := space.space
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp only [offset,bytes,msm]
      omega
    | _+11 => omega

def stride (n : Address) : Nat → Address
  | 0 | 1 => n * 8#64
  | 2 | 3 => n * 144#64
  | 4 => n <<< 11
  | 5 | 6 | 7 | 8 => n <<< 5
  | _ => n * 2160#64 + 112#64

def pointer (work n : Address) : Nat → Address
  | 0 => work + 278528#64
  | i+1 => pointer work n i + stride n i

theorem stride_eq (n i : Nat) (lt : i < 10) :
    stride (BitVec.ofNat 64 n) i = BitVec.ofNat 64 (bytes n i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
    simp only [stride,bytes,BitVec.ofNat_mul]
    rw [BitVec.mul_comm] <;> exact BitVec.shiftLeft_eq_mul_twoPow _ _
  | 9 =>
    simp only [stride,bytes,BitVec.ofNat_add,BitVec.ofNat_mul]
    rw [BitVec.add_comm,BitVec.mul_comm]
  | _+10 => omega

theorem location (l : Layout) (v : Input) (i : Nat) (lt : i < 11) :
    pointer (l.work + 8) (BitVec.ofNat 64 v.commitments.size) i = (area l v i).base := by
  unfold area slot Crypto.HMACSHA256.regionSlice Layout.scratch
  dsimp only
  induction i with
  | zero => rw [pointer,offset,BitVec.add_assoc]; rfl
  | succ i ih =>
    rw [pointer,offset,ih (by omega),stride_eq _ _ (by omega),BitVec.add_assoc,
      ← BitVec.ofNat_add,Nat.add_assoc]

/-- The x86-64 wrapper also saves the loop counter in the stack frame. -/
def install (spill : Bool) (m : Arm64.Memory) (sp work n : Address) :=
  let p := writeWords m sp (pointer work n) 11
  let q := if spill then p.write64 (sp + 104#64) 0 else p
  q.write64 (sp + 88#64) 0

variable (spill : Bool) (m : Arm64.Memory) (sp work n : Address)

theorem outside : Preserved sp 112 m (install spill m sp work n) := by
  have init : Preserved sp 112 m (writeWords m sp (pointer work n) 11) :=
    fun q h => writeWords_outside _ _ _ _ q (by omega)
  unfold install
  split
  · exact (init.write _ _ (by decide)).write _ _ (by decide)
  · exact init.write _ _ (by decide)

theorem read (i : Fin 11) :
    (install spill m sp work n).read64 (sp + BitVec.ofNat 64 (8 * i.val)) = pointer work n i.val := by
  have a : ∀ i : Fin 11, ∀ j : Fin 8,
      8 ≤ (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - 88#64).toNat := by decide +kernel
  have b : ∀ i : Fin 11, ∀ j : Fin 8,
      8 ≤ (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - 104#64).toNat := by decide +kernel
  cases spill <;> simp only [install,if_true,if_false,Bool.false_eq_true,other _ _ _ _ _ (a i),
    other _ _ _ _ _ (b i),writeWords_word _ _ _ _ _ i.isLt (by decide)]

theorem zero : (install spill m sp work n).read64 (sp + 88#64) = 0 := same _ _ _

#print axioms usable
#print axioms separate
#print axioms location
#print axioms outside
#print axioms read
#print axioms zero
end Crypto.Kzg.VerifyCellKzgProofBatch.Columns
