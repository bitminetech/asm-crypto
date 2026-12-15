import Proofs.KzgBatchInverse.Operands

namespace Crypto.Kzg.BatchInverse
open Crypto.Baseline (Region)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

inductive ProductSite
  | forward | output | suffix
  deriving DecidableEq

namespace ProductSite

def site : ProductSite → Site
  | .forward => .forward
  | .output => .output
  | .suffix => .suffix

theorem mul (k : ProductSite) : k.site ≠ Site.invert := by cases k <;> decide

def left (r : Request) (f : Stack) (i : Nat) : ProductSite → Region
  | .forward => f.product
  | .output => slot r.dest i
  | .suffix => f.inverse

def right (r : Request) (f : Stack) (i : Nat) : ProductSite → Region
  | .output => f.inverse
  | _ => slot r.source i

def dest (f : Stack) : ProductSite → Region
  | .forward => f.inverse
  | _ => f.product

theorem blocks {r : Request} {f : Stack} {i : Nat} (k : ProductSite)
    (l : Layout r f) (hi : i < r.count) :
    ProductArgs r f (k.left r f i) (k.right r f i) (k.dest f) := by
  cases k with
  | forward => exact l.forward hi
  | output => exact l.emit hi
  | suffix => exact l.suffix hi

structure Inputs (r : Request) (f : Stack) (i : Nat) (k : ProductSite)
    (m : Arm64.Memory) (x y : Fr) : Prop where
  bound : i < r.count
  first : residue m (k.left r f i).base = encodeValue x
  second : residue m (k.right r f i).base = encodeValue y

end ProductSite
end Crypto.Kzg.BatchInverse
