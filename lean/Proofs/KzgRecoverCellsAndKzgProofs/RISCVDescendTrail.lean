import Proofs.KzgRecoverCellsAndKzgProofs.RISCVDescendBack

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Descending
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Path Installed)
open Transform (Log)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Short (Launch value digit temp Changed)
open Arena (area Impact)

open FactorCall (Current Scaled Bound Keep)
open Short (Partial Holds)
open Factor (product)

variable {l : Layout} {v : Input} {c : Context} {s t u w r z : CPU} {xs log tr : Log}
  {i : Nat} {x : Fr} {p : Array Fr}

open FactorCall
attribute [local irreducible] move

inductive Trail (c : Context) (l : Layout) (v : Input) (u r : CPU) : Log → CPU → Prop where
  | start : Trail c l v u r [] r
  | test {s : CPU} {i : Nat} {xs tr : Log} :
      Trail c l v u r xs s → Gate c .test s → Bound l v u s i → i ≤ 64 →
      Path c s tr (move .test s) → Trail c l v u r (xs ++ tr) (move .test s)
  | back {s : CPU} {i : Nat} {xs tr : Log} :
      Trail c l v u r xs s → Gate c .back s → Bound l v u s i → 0 < i →
      Path c s tr (move .back s) → Trail c l v u r (xs ++ tr) (move .back s)
  | multiply {s t : CPU} {zero : Bool} {j : Product.Site zero c s} {xs tr log : Log} :
      Trail c l v u r xs s → Product.Ran j tr log t →
      Impact l v (stack u) (temp true) s.mem t.mem →
      Trail c l v u r (xs ++ (tr ++ log)) t
  | subtract {s t : CPU} {j : Minus.Site c s} {xs tr log : Log} :
      Trail c l v u r xs s → Minus.Ran j tr log t →
      Impact l v (stack u) .short s.mem t.mem →
      Trail c l v u r (xs ++ (tr ++ log)) t
  | negate {s t : CPU} {j : Constant.Site c s} {xs tr log : Log} :
      Trail c l v u r xs s → Constant.Ran j tr log t →
      Impact l v (stack u) .short s.mem t.mem →
      Trail c l v u r (xs ++ (tr ++ log)) t

structure Rights (c : Context) (l : Layout) (v : Input) (u r : CPU) (p : Array Fr) (x : Fr) : Prop where
  test : ∀ {s i xs}, Trail c l v u r xs s → Current l v u p x i s →
    s.pc = c.base + 540#64 → Gate c .test s
  mul : ∀ {s i xs}, Trail c l v u r xs s → Current l v u p x i s →
    s.pc = c.base + (if i = 0 then 608#64 else 544#64) →
    Nonempty (Product.Site (decide (i = 0)) c s)
  sub : ∀ {s i xs}, Trail c l v u r xs s → Scaled l v u p x i s → 0 < i →
    s.pc = c.base + 578#64 → Nonempty (Minus.Site c s)
  neg : ∀ {s xs}, Trail c l v u r xs s → Scaled l v u p x 0 s →
    s.pc = c.base + 630#64 → Nonempty (Constant.Site c s)
  back : ∀ {s i xs}, Trail c l v u r xs s → Bound l v u s i → 0 < i →
    s.pc = c.base + 604#64 → Gate c .back s

theorem initial : Trail c l v u r [] r := .start

#print axioms initial
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Descending
