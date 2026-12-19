import Proofs.Secp256k1Sign.RISCVMacPath
import Proofs.Secp256k1Sign.FiniteCost
import Proofs.Secp256k1PointMul.RISCVNative

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.Baseline (Authority)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
attribute [local irreducible] macEntry launchEvents macEvents
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32

def MacCost (base : BitVec 64) (site addr size cost : Nat) : Prop :=
  ∃ (j : MacIndex) (s : CPU), ∃ c events o, MacCore base j s c events o ∧
    j.val = site ∧ (s.reg 2).toNat = addr ∧ c.m.size = size ∧
    (macEvents j s events o).length = cost

variable {base }

theorem MacCost.unique {i addr size x y} (left : MacCost base i addr size x)
    (right : MacCost base i addr size y) : x = y := by
  obtain ⟨j,s,c,xs,u,h,rfl,rfl,rfl,rfl⟩ := left
  obtain ⟨l,t,d,ys,v,g,hj,sp,sz,rfl⟩ := right
  have eq : l = j := Fin.ext hj
  subst l
  have same : (s.reg 2) = t.reg 2 := BitVec.eq_of_toNat_eq sp.symm
  have sizes : shape c = shape d := Prod.ext (h.keyBytes.trans g.keyBytes.symm) sz.symm
  have eq := mac_core_public h g same sizes
  simp only [macEvents,List.length_append,PointMul.RISCV64.observations_length]
  exact congrArg (· + _) (by simpa only [List.length_append] using congrArg List.length eq)

def DigestBudget (base : BitVec 64) (b : Nat) : Prop :=
  ∀ {j s c events t}, MacPath base j s c events t → events.length ≤ b

theorem digest_budget (base : BitVec 64) : ∃ b, DigestBudget base b := by
  obtain ⟨b,upper⟩ := mac_uniform_cost 3 (MacCost base) (fun _ _ _ _ _ => MacCost.unique)
  refine ⟨b,?_⟩
  intro j s c events t path
  cases path with
  | @run xs o h _ _ =>
    exact upper j.val j.isLt (s.reg 2).toNat (s.reg 2).isLt c.m.size (Nat.lt_succ_of_le h.messageBytes)
      _ ⟨j,s,c,xs,o,h,rfl,rfl,rfl,rfl⟩

end Crypto.Secp256k1.Sign.RISCV64
