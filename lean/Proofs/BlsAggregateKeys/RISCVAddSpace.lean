import Proofs.BlsAggregateKeys.AddRegions
import Proofs.BlsAggregateKeys.RISCVSaved

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG1AddAffine (Layout)
open Crypto.Baseline (Region)

theorem add_regions (s : CPU) (g : (layoutAt s).Good) (l : Layout)
    (first : l.first = (layoutAt s).low) (second : l.second = (layoutAt s).low + 144#64)
    (dest : l.destination = (layoutAt s).low + 240#64) :
    AddRegions (layoutAt s) 240 (addStack s) l :=
  ⟨g,by decide,by change 240 + 144 + 112 ≤ 496;decide,
    g.extent 1360 1408 (by change 1360 + 1408 ≤ 3264;decide),
    g.subset 1360 1408 0 2768 (by decide) (by decide) (by change 0 + 2768 ≤ 3264;decide),
    first,second,dest⟩

end Crypto.BlsAggregateKeys.RISCV64
