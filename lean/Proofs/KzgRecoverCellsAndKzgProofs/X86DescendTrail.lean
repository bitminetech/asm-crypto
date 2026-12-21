import Proofs.KzgRecoverCellsAndKzgProofs.X86DescendBack

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Descending
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Path Installed)
open Transform (Log)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Short (Launch value digit temp Changed)
open Arena (area Impact)
open Crypto.X86_64 (byteView)

open FactorCall (Current Scaled Bound Keep)
open Short (Partial Holds)
open Factor (product)

variable {l : Layout} {v : Input} {c : Context} {s t u w r z : Cpu} {xs log tr : Log}
  {i : Nat} {x : Fr} {p : Array Fr}

open FactorCall
attribute [local irreducible] move

inductive Trail (c : Context) (l : Layout) (v : Input) (u r : Cpu) : Log → Cpu → Prop where
  | start : Trail c l v u r [] r
  | test {s : Cpu} {i : Nat} {xs tr : Log} :
      Trail c l v u r xs s → Gate c .test s → Bound l v u s i → i ≤ 64 →
      Path c s tr (move .test s) → Trail c l v u r (xs ++ tr) (move .test s)
  | back {s : Cpu} {i : Nat} {xs tr : Log} :
      Trail c l v u r xs s → Gate c .back s → Bound l v u s i → 0 < i →
      Path c s tr (move .back s) → Trail c l v u r (xs ++ tr) (move .back s)
  | multiply {s t : Cpu} {zero : Bool} {j : Product.Site zero c s} {xs tr log : Log} :
      Trail c l v u r xs s → Product.Ran j tr log t →
      Impact l v (stack u) (temp false) (byteView s.mem) (byteView t.mem) →
      Trail c l v u r (xs ++ (tr ++ log)) t
  | subtract {s t : Cpu} {j : Minus.Site c s} {xs tr log : Log} :
      Trail c l v u r xs s → Minus.Ran j tr log t →
      Impact l v (stack u) .short (byteView s.mem) (byteView t.mem) →
      Trail c l v u r (xs ++ (tr ++ log)) t
  | negate {s t : Cpu} {j : Constant.Site c s} {xs tr log : Log} :
      Trail c l v u r xs s → Constant.Ran j tr log t →
      Impact l v (stack u) .short (byteView s.mem) (byteView t.mem) →
      Trail c l v u r (xs ++ (tr ++ log)) t

structure Rights (c : Context) (l : Layout) (v : Input) (u r : Cpu) (p : Array Fr) (x : Fr) : Prop where
  test : ∀ {s i xs}, Trail c l v u r xs s → Current l v u p x i s →
    s.rip = c.base + 644#64 → Gate c .test s
  mul : ∀ {s i xs}, Trail c l v u r xs s → Current l v u p x i s →
    s.rip = c.base + (if i = 0 then 729#64 else 652#64) →
    Nonempty (Product.Site (decide (i = 0)) c s)
  sub : ∀ {s i xs}, Trail c l v u r xs s → Scaled l v u p x i s → 0 < i →
    s.rip = c.base + 688#64 → Nonempty (Minus.Site c s)
  neg : ∀ {s xs}, Trail c l v u r xs s → Scaled l v u p x 0 s →
    s.rip = c.base + 751#64 → Nonempty (Constant.Site c s)
  back : ∀ {s i xs}, Trail c l v u r xs s → Bound l v u s i → 0 < i →
    s.rip = c.base + 721#64 → Gate c .back s

theorem initial : Trail c l v u r [] r := .start

#print axioms initial
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Descending
