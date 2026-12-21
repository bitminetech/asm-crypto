import Proofs.KzgRecoverCellsAndKzgProofs.ArenaFrame
import Proofs.KzgRecoverCellsAndKzgProofs.Prefixes
import Proofs.KzgVerifyCellKzgProofBatch.TotalClear
import Proofs.KzgRootsOfUnity.Output

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3400000

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Arena
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Totals (Clear)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
open Crypto.Kzg.RootsOfUnity (Prefix outputRegion element element_valid element_contains)
open Crypto.Kzg.Fft (Represents cells)
open EthLib.Cryptography.Kzg (CosetEvals)
open Table (Room)

def Roots (l : Layout) (v : Input) (m : Arm64.Memory) :=
  Prefix m (area l v .roots).base 8192 8192

def VectorAt (l : Layout) (v : Input) (a : Area) (m : Arm64.Memory) (x : Pipeline.Block) :=
  Represents (cells (area l v a) m) x

variable {l : Layout} {v : Input} {k : Stack} {a : Area} {m n : Arm64.Memory}
  {r : Region} {d : Nat}

theorem preservePrefix (valid : r.Valid) (size : r.bytes = 32 * d)
    (h : Prefix m r.base d d) (same : Unchanged m n r) : Prefix n r.base d d := by
  have eq : outputRegion r.base d = r := by cases r; simp_all [outputRegion]
  have extent : (outputRegion r.base d).Valid := eq.symm ▸ valid
  intro i lt
  have fixed := block_read_same (element r.base i) (element_valid extent lt)
    (by rfl : 32 ≤ (element r.base i).bytes)
    (fun q hit => same q (eq ▸ element_contains extent lt hit))
  exact (congrArg Crypto.P256.ModAdd.Words.value fixed).trans (h i lt)

theorem Impact.roots (h : Impact l v k a m n) (r : Room l v k)
    (ne : a ≠ .roots) (roots : Roots l v m) : Roots l v n :=
  preservePrefix (r := area l v .roots) (usable r.space.valid r.ready .roots).valid rfl
    roots (h.other r ne)

theorem cleared (h : Clear (area l v a).base 262144 m n)
    (r : Room l v k) (size : bytes a = 262144) :
    Impact l v k a m n ∧ VectorAt l v a n Pipeline.empty := by
  constructor
  · constructor
    intro q _ _ miss
    have valid : (area l v a).Valid := (usable r.space.valid r.ready a).valid
    have away := caller_outside_delta _ valid q miss
    change bytes a ≤ _ at away
    exact h.frame q (size ▸ away)
  · intro i hi
    change i < 8192 at hi
    rw [Pipeline.empty,Vector.getElem_replicate]
    exact h.zero.scalar (i := 32 * i) (by omega)

#print axioms preservePrefix
#print axioms Impact.roots
#print axioms cleared
end Crypto.Kzg.RecoverCellsAndKzgProofs.Arena
