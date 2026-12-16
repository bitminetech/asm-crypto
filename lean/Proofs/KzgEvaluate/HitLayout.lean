import Proofs.KzgEvaluate.Search
import Proofs.KzgEvaluate.Constants

namespace Crypto.Kzg.Evaluate
open Crypto.Kzg.BatchInverse (slot Stack)

theorem Layout.hitApart {r : Request} {f : Stack} {i : Nat}
    (l : Layout r f) (hi : i < 4096) : (slot r.input i).Disjoint r.dest := by
  intro p hp
  have part : r.input.Contains p := Crypto.HMACSHA256.regionSlice_inside _ _ _ l.valid.poly
    (by change 32*i+32 ≤ 131072;omega) _ hp.1
  exact l.valid.fixed p (.inr part) (.inr hp.2)

end Crypto.Kzg.Evaluate
