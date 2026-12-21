import Proofs.KzgRecoverCellsAndKzgProofs.ARMDescendBack

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Descending
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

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

variable {l : Layout} {v : Input} {c : Context} {s t u w r z : State} {xs log tr : Log}
  {i : Nat} {x : Fr} {p : Array Fr}

open FactorCall
attribute [local irreducible] move

inductive Trail (c : Context) (l : Layout) (v : Input) (u r : State) : Log → State → Prop where
  | start : Trail c l v u r [] r
  | test {s : State} {i : Nat} {xs tr : Log} :
      Trail c l v u r xs s → Gate c .test s → Bound l v u s i → i ≤ 64 →
      Path c s tr (move .test s) → Trail c l v u r (xs ++ tr) (move .test s)
  | back {s : State} {i : Nat} {xs tr : Log} :
      Trail c l v u r xs s → Gate c .back s → Bound l v u s i → 0 < i →
      Path c s tr (move .back s) → Trail c l v u r (xs ++ tr) (move .back s)
  | multiply {s t : State} {zero : Bool} {j : Product.Site zero c s} {xs tr log : Log} :
      Trail c l v u r xs s → Product.Ran j tr log t →
      Impact l v (stack u) (temp false) s.mem t.mem →
      Trail c l v u r (xs ++ (tr ++ log)) t
  | subtract {s t : State} {j : Minus.Site c s} {xs tr log : Log} :
      Trail c l v u r xs s → Minus.Ran j tr log t →
      Impact l v (stack u) .short s.mem t.mem →
      Trail c l v u r (xs ++ (tr ++ log)) t
  | negate {s t : State} {j : Constant.Site c s} {xs tr log : Log} :
      Trail c l v u r xs s → Constant.Ran j tr log t →
      Impact l v (stack u) .short s.mem t.mem →
      Trail c l v u r (xs ++ (tr ++ log)) t

structure Rights (c : Context) (l : Layout) (v : Input) (u r : State) (p : Array Fr) (x : Fr) : Prop where
  test : ∀ {s i xs}, Trail c l v u r xs s → Current l v u p x i s →
    s.pc = c.base + 556#64 → Gate c .test s
  mul : ∀ {s i xs}, Trail c l v u r xs s → Current l v u p x i s →
    s.pc = c.base + (if i = 0 then 608#64 else 560#64) →
    Nonempty (Product.Site (decide (i = 0)) c s)
  sub : ∀ {s i xs}, Trail c l v u r xs s → Scaled l v u p x i s → 0 < i →
    s.pc = c.base + 580#64 → Nonempty (Minus.Site c s)
  neg : ∀ {s xs}, Trail c l v u r xs s → Scaled l v u p x 0 s →
    s.pc = c.base + 628#64 → Nonempty (Constant.Site c s)
  back : ∀ {s i xs}, Trail c l v u r xs s → Bound l v u s i → 0 < i →
    s.pc = c.base + 600#64 → Gate c .back s

theorem initial : Trail c l v u r [] r := .start

#print axioms initial
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Descending
