import Proofs.Secp256k1Sign.X86MacPath
import Proofs.Secp256k1Sign.FiniteCost
import Proofs.Secp256k1ECDH.X86Prefix

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.Baseline (Authority)
open X86

set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
attribute [local irreducible] macEntry launchEvents macEvents
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32

def MacCost (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (site addr size cost : Nat) : Prop :=
  ∃ (a : Authority) (j : MacIndex) (s : Cpu), ∃ c events o, MacCore fast os base a j s c events o ∧
    j.val = site ∧ (s.regs.get .rsp).toNat = addr ∧ c.m.size = size ∧
    (macEvents os j s events o).length = cost

variable {fast os base }

theorem MacCost.unique {i addr size x y} (left : MacCost fast os base i addr size x)
    (right : MacCost fast os base i addr size y) : x = y := by
  obtain ⟨a,j,s,c,xs,u,h,rfl,rfl,rfl,rfl⟩ := left
  obtain ⟨b,l,t,d,ys,v,g,hj,sp,sz,rfl⟩ := right
  have eq : l = j := Fin.ext hj
  subst l
  have same : (s.regs.get .rsp) = t.regs.get .rsp := BitVec.eq_of_toNat_eq sp.symm
  have sizes : shape c = shape d := Prod.ext (h.keyBytes.trans g.keyBytes.symm) sz.symm
  have eq := mac_core_public h g same sizes
  simp only [macEvents,List.length_append,ECDH.X86_64.parent_trace_length]
  exact congrArg (· + _) (by simpa only [List.length_append] using congrArg List.length eq)

def DigestBudget (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (b : Nat) : Prop :=
  ∀ {a j s c events t}, MacPath fast os base a j s c events t → events.length ≤ b

theorem digest_budget (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) : ∃ b, DigestBudget fast os base b := by
  obtain ⟨b,upper⟩ := mac_uniform_cost 5 (MacCost fast os base) (fun _ _ _ _ _ => MacCost.unique)
  refine ⟨b,?_⟩
  intro a j s c events t path
  cases path with
  | @run xs o h _ _ =>
    exact upper j.val j.isLt (s.regs.get .rsp).toNat (s.regs.get .rsp).isLt c.m.size (Nat.lt_succ_of_le h.messageBytes)
      _ ⟨a,j,s,c,xs,o,h,rfl,rfl,rfl,rfl⟩

end Crypto.Secp256k1.Sign.X86_64
