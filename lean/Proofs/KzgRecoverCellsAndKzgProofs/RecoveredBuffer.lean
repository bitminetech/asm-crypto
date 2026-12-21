import Proofs.KzgRecoverCellsAndKzgProofs.Transforms

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 1400000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs
open Arena (area VectorAt)
open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open Crypto.Kzg.FrInverse (decode_encodeValue encoded_canonical)
open Crypto.Kzg.Fft (cells values)
open Crypto.Baseline (Region)

variable {l : Layout} {v : Input} {ys : Array CosetEvals} {m : Arm64.Memory}

theorem child_cells (l : Layout) (v : Input) (m : Arm64.Memory) :
    cells (l.child v).input m = cells (area l v .extended) m := rfl

private theorem readPrefix (xs : Array EthLib.Cryptography.Bls.Fr) (width : xs.size = 8192)
    (h : VectorAt l v .extended m ⟨xs,width⟩) (i : Fin 4096) :
    ((l.child v).coefficients m)[i] = xs[i.val]'(by omega) := by
  have eq := h i.val (by change _ < 8192;omega)
  change ((l.child v).coefficients m)[i.val] = _
  rw [Fk20.Request.coefficients,values,Vector.getElem_ofFn,child_cells]
  rw [eq,decode_encodeValue]
  rfl

theorem recovered_buffer (ready : Ready v) (parsed : v.cells.mapM cellToCosetEvals = .ok ys)
    (data : VectorAt l v .extended m (Transforms.output v ys .restore)) :
    Recovered v ((l.child v).coefficients m) := by
  apply Pipeline.recovered ready parsed
  apply Pipeline.extract
  exact readPrefix (Pipeline.restored v ys) (Pipeline.restoredSize v ys) data

theorem recovered_canonical (data : VectorAt l v .extended m (Transforms.output v ys .restore)) :
    Fft.Canonical (l.child v).input m 4096 := by
  intro i hi
  rw [child_cells,data i (by change _ < 8192;omega)]
  exact encoded_canonical _

#print axioms child_cells
#print axioms recovered_buffer
#print axioms recovered_canonical
end Crypto.Kzg.RecoverCellsAndKzgProofs
