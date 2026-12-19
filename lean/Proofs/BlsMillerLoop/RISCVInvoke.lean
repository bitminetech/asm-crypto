import Proofs.BlsMillerLoop.RISCVSites
import Proofs.BlsMillerLoop.RISCVSchedule

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (Op execute observations DataGrants)

open Crypto.BlsMillerLoop.Image

inductive Site where
  | square | double | addition | doubleLine | addLine

def Site.offset : Site → Nat
  | .square => 212
  | .double => 262
  | .addition => 276
  | .doubleLine => 288
  | .addLine => 288

def Site.beginAt : Site → Nat
  | .square => 208
  | .double => 256
  | .addition => 268
  | .doubleLine => 280
  | .addLine => 280

def Site.argBytes : Site → Nat
  | .square => 4
  | .double => 6
  | .addition => 8
  | .doubleLine => 8
  | .addLine => 8

def Site.delta : Site → Int
  | .square => riscvSquareDelta
  | .double => riscvDoubleDelta
  | .addition => riscvAddDelta
  | .doubleLine => riscvMulLineDelta
  | .addLine => riscvMulLineDelta

def Site.args : Site → List Op
  | .square => squareArgs
  | .double => stepArgs false
  | .addition => stepArgs true
  | .doubleLine => mulArgs
  | .addLine => mulArgs

def Site.branch (k : Site) := call k.delta k.offset
def Site.child (k : Site) (base : Word) (s : Crypto.RISCV64.CPU) :=
  entered base k.offset k.delta (execute k.args s)

theorem Site.position (k : Site) : k.beginAt + k.argBytes = k.offset := by
  cases k <;> rfl

theorem Site.pc {s t : Crypto.RISCV64.CPU} {base : Word} (k : Site)
    (start : s.pc = base + BitVec.ofNat 64 k.beginAt)
    (prepared : Prepared s t (BitVec.ofNat 64 k.argBytes)) :
    t.pc = base + BitVec.ofNat 64 k.offset := by
  rw [prepared.pc,start,BitVec.add_assoc,← BitVec.ofNat_add,k.position]

theorem Site.checked (k : Site) :
    checkFragment k.beginAt k.args = true ∧ checkFragment k.offset [k.branch] = true := by
  cases k <;> decide +kernel

theorem Site.grants (k : Site) (s : CPU) : DataGrants k.args s := by
  cases k
  · exact ⟨rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,trivial⟩
  all_goals exact ⟨rfl,rfl,rfl,trivial⟩

theorem Site.replay {s start : CPU} (k : Site) (places : Placed start s)
    (pc : s.pc = start.pc + BitVec.ofNat 64 k.beginAt)
    (p : Prepared s (execute k.args s) (BitVec.ofNat 64 k.argBytes)) :
    Path start s (observations k.args s ++ [k.branch.accesses (execute k.args s)])
      (k.child start.pc s) := by
  obtain ⟨check,atSite⟩ := k.checked
  have front := fragment_observations check pc places (k.grants s)
  have h := k.pc pc p
  have branch := fragment_observations atSite h (front.keeps_placement places) ⟨rfl,trivial⟩
  change LinkedReplay start.pc _ _ (k.branch.step (execute k.args s)) at branch
  rw [Site.branch,call_effect start.pc k.offset k.delta _ h] at branch
  exact .wrapper (front.append branch)

#print axioms Site.position
#print axioms Site.pc
#print axioms Site.checked
#print axioms Site.grants
#print axioms Site.replay

end Crypto.BlsMillerLoop.RISCV64
