import Proofs.KzgBatchInverse.Operands
import Proofs.KzgBatchInverse.Copy

namespace Crypto.Kzg.BatchInverse
open Crypto.Baseline

def Transfer.src (k : Transfer) (f : Stack) : Region := ⟨k.source f.low,32⟩
def Transfer.dst (k : Transfer) (f : Stack) (o : Region) : Region := ⟨k.dest f.low o.base,32⟩

structure Transport (r : Request) (f : Stack) (i : Nat) (k : Transfer) : Prop where
  read : Block r f (k.src f)
  write : Block r f (k.dst f (slot r.dest i))
  inside : ∀ p, (k.dst f (slot r.dest i)).Contains p → f.area.Contains p ∨ r.dest.Contains p
  apart : (k.src f).Disjoint (k.dst f (slot r.dest i))

theorem Layout.transport {r : Request} {f : Stack} {i : Nat} (l : Layout r f)
    (hi : i < r.count) (k : Transfer) : Transport r f i k := by
  have g := l.good.blocks
  cases k with
  | output => exact ⟨l.product,l.output hi,fun p hp => .inr (l.valid.writes hi p hp),(l.emit hi).first⟩
  | product => exact ⟨l.inverse,l.product,fun p hp => .inl (g.2.2.2.1 p hp),flip_disjoint g.2.2.1⟩
  | inverse => exact ⟨l.product,l.inverse,fun p hp => .inl (g.2.2.2.2.1 p hp),g.2.2.1⟩

end Crypto.Kzg.BatchInverse
