import Proofs.KzgRecoverCellsAndKzgProofs.ZeroBuffer
import Proofs.KzgFft.Values

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 300000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Arena
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
open Crypto.Kzg.Fft (Reversed permute permute_eq)
open Crypto.Kzg.BatchInverse (slot)
open EthLib.Cryptography.Kzg (CosetEvals)
open Table (Room)

def permuted (v : Input) (cells : Array CosetEvals) : Pipeline.Block :=
  permute (k := 13) (Pipeline.filled v cells)

attribute [local irreducible] Pipeline.filled

theorem permuted_eq (v : Input) (cells : Array CosetEvals) :
    (permuted v cells).toArray = Pipeline.extended v cells :=
  by
    unfold permuted Pipeline.extended
    exact permute_eq (k := 13) (Pipeline.filled v cells)

def Reduced (l : Layout) (v : Input) (m : Arm64.Memory) :=
  RootsOfUnity.Prefix m (area l v .reduced).base 128 128

variable {l : Layout} {v : Input} {k : Stack} {a b : Area} {m n : Arm64.Memory}
  {x : Pipeline.Block} {cells : Array CosetEvals}

theorem VectorAt.keep (h : VectorAt l v a m x) (r : Room l v k)
    (size : (area l v a).bytes = 262144) (same : Unchanged m n (area l v a)) :
    VectorAt l v a n x := by
  intro i hi
  have valid := (usable r.space.valid r.ready a).valid
  change i < 8192 at hi
  have fit : 32 * i + 32 ≤ (area l v a).bytes := by omega
  have eq := block_read_same (slot (area l v a) i) (regionSlice_valid _ _ _ valid fit)
    (by rfl : 32 ≤ (slot (area l v a) i).bytes)
    (fun q hit => same q (regionSlice_inside _ _ _ valid fit q hit))
  exact (congrArg Crypto.P256.ModAdd.Words.value eq).trans (h i hi)

theorem Impact.vector (h : Impact l v k b m n) (r : Room l v k) (ne : b ≠ a)
    (size : (area l v a).bytes = 262144) (prev : VectorAt l v a m x) :
    VectorAt l v a n x :=
  prev.keep r size (h.other r ne)

theorem Impact.reduced (h : Impact l v k a m n) (r : Room l v k)
    (ne : a ≠ .reduced) (roots : Reduced l v m) : Reduced l v n :=
  preservePrefix (usable r.space.valid r.ready .reduced).valid rfl roots (h.other r ne)

theorem reversed (h : Reversed (area l v .extended) m n 13)
    (prev : VectorAt l v .extended m (Pipeline.filled v cells)) :
    VectorAt l v .extended n (permuted v cells) :=
  by
    unfold VectorAt permuted
    exact Reversed.rep (k := 13) (x := Pipeline.filled v cells) h prev

#print axioms permuted_eq
#print axioms VectorAt.keep
#print axioms Impact.vector
#print axioms Impact.reduced
#print axioms reversed
end Crypto.Kzg.RecoverCellsAndKzgProofs.Arena
