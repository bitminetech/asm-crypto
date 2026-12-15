import Proofs.KzgBatchInverse.Memory

namespace Crypto.Kzg.BatchInverse
open Crypto.Baseline (Address Region)
open Crypto.BlsG1Neg (copiedMemory copied_words_memory copyRegion)

inductive Transfer
  | output
  | product
  | inverse

def Transfer.source (k : Transfer) (sp : Address) :=
  match k with
  | .product => sp + 32#64
  | _ => sp

def Transfer.dest (k : Transfer) (sp out : Address) :=
  match k with
  | .output => out
  | .product => sp
  | .inverse => sp + 32#64

theorem stored_transfer (m : Arm64.Memory) (src dst : Region)
    (sv : src.Valid) (dv : dst.Valid) (sw : src.bytes = 32) (dw : dst.bytes = 32)
    (sep : src.Disjoint dst) :
    Stored dst m (copiedMemory 4 m src.base dst.base) (residue m src.base) := by
  have a : copyRegion src.base 4 = src := by cases src; simp_all [copyRegion]
  have b : copyRegion dst.base 4 = dst := by cases dst; simp_all [copyRegion]
  rw [copied_words_memory _ _ _ _ (by rwa [a]) (by rwa [b]) (by rwa [a,b])]
  exact stored_copy m dst dv dw src.base

end Crypto.Kzg.BatchInverse
