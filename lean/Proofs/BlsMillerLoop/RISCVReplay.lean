import Proofs.BlsMillerLoop.RISCVWrapperSail
import Proofs.BlsFp12CyclotomicPow.RISCVReplay

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (Op observations execute DataGrants fetch_head)

structure Placed (start s : CPU) : Prop where
  loaded : LinkedCodeLoaded start.pc s.mem
  exec : s.mem.canExec start.pc (byteLength riscvInstructions + 2) = true
  even : start.pc.toNat % 2 = 0

theorem Placed.step {start s : CPU} (p : Placed start s) (op : Op)
    (grants : (op.accesses s).all (Access.permitted s.mem) = true) :
    Placed start (op.step s) := by
  refine ⟨p.loaded.after_step grants,(allPerm_true_iff _ _ _ _).mpr ?_,p.even⟩
  intro j hj
  rw [op.permissions]
  exact (allPerm_true_iff _ _ _ _).mp p.exec j hj

theorem LinkedReplay.keeps_placement {start s t : CPU} {es : List (List Access)}
    (h : LinkedReplay start.pc s es t) (p : Placed start s) : Placed start t := by
  induction h with
  | nil => exact p
  | step _ grants _ ih => exact ih (p.step _ grants)

inductive Ready (start : CPU) : CPU → List Op → Prop where
  | nil (s : CPU) : Ready start s []
  | cons {s : CPU} {op : Op} {tail : List Op} (off : Nat)
      (pc : s.pc = start.pc + BitVec.ofNat 64 off) (fits : off < 2^64)
      (decode : decodeAt off = some op)
      (grants : (op.accesses s).all (Access.permitted s.mem) = true)
      (rest : Ready start (op.step s) tail) : Ready start s (op :: tail)

theorem replay_observations {start s : CPU} {ops : List Op}
    (ready : Ready start s ops) (placed : Placed start s) :
    LinkedReplay start.pc s (observations ops s) (execute ops s) := by
  induction ready with
  | nil => exact .nil _
  | cons off pc fits atSite grants _ ih =>
    exact .step (fetch_loaded placed.loaded pc fits atSite) grants (ih (placed.step _ grants))

theorem step_at {start s : CPU} (placed : Placed start s) (off : Nat) (op : Op)
    (pc : s.pc = start.pc + BitVec.ofNat 64 off) (fits : off < 2^64) (decoded : decodeAt off = some op)
    (grants : (op.accesses s).all (Access.permitted s.mem) = true) :
    LinkedReplay start.pc s [op.accesses s] (op.step s) :=
  .step (fetch_loaded placed.loaded pc fits decoded) grants (.nil _)

theorem Placed.fetch_permitted {start s : CPU} (placed : Placed start s) (off width : Nat)
    (pc : s.pc = start.pc + BitVec.ofNat 64 off) (fits : off + width ≤ byteLength riscvInstructions + 2)
    (evenOff : off % 2 = 0) : (Access.fetch s.pc width).permitted s.mem = true := by
  have even : s.pc.toNat % 2 = 0 := by
    rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    simp [evenOff, show start.pc.toNat % 2 = 0 from placed.even]
  simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
  refine ⟨even, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro j bound
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have inside : off + j < byteLength riscvInstructions + 2 := by omega
  exact (allPerm_true_iff _ _ _ _).mp placed.exec (off+j) inside

def checkFragment : Nat → List Op → Bool
  | _, [] => true
  | off, op :: tail =>
    decide (decodeAt off = some op ∧ off % 2 = 0 ∧ off + op.width ≤ byteLength riscvInstructions ∧ off < 2^64) &&
      (tail.isEmpty || op.linear) && checkFragment (off + op.width) tail

theorem fragment_ready {start s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment off ops = true) (pc : s.pc = start.pc + BitVec.ofNat 64 off)
    (placed : Placed start s) (data : DataGrants ops s) : Ready start s ops := by
  induction ops generalizing off s with
  | nil => exact .nil _
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨code, even, inside, fits⟩, linear⟩, after⟩ := checked
    have head : (Access.fetch s.pc op.width).permitted s.mem = true :=
      placed.fetch_permitted off op.width pc (by omega) even
    have grants : (op.accesses s).all (Access.permitted s.mem) = true := by
      rw [fetch_head op s]
      exact Bool.and_eq_true_iff.mpr ⟨head, data.1⟩
    refine .cons off pc fits code grants ?_
    cases tail with
    | nil => exact .nil _
    | cons j rest =>
      have moved := op.linear_pc s (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at moved
      exact ih after moved (placed.step _ grants) data.2


theorem fragment_observations {start s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment off ops = true) (pc : s.pc = start.pc + BitVec.ofNat 64 off)
    (placed : Placed start s) (data : DataGrants ops s) :
    LinkedReplay start.pc s (observations ops s) (execute ops s) :=
  replay_observations (fragment_ready checked pc placed data) placed

#print axioms Placed.step
#print axioms LinkedReplay.keeps_placement
#print axioms replay_observations
#print axioms step_at
#print axioms Placed.fetch_permitted
#print axioms fragment_ready
#print axioms fragment_observations

end Crypto.BlsMillerLoop.RISCV64
