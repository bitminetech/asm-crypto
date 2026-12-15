import Proofs.BlsAggregateKeys.AddRegions
import Proofs.BlsAggregateKeys.ARMSaved

namespace Crypto.BlsAggregateKeys.ARM64
open Arm64 (State)
open Crypto.BlsG1AddAffine (Layout)
open Crypto.Baseline (Region)

theorem add_regions (s : State) (g : (layoutAt s).Good) (l : Layout)
    (first : l.first = (layoutAt s).low) (second : l.second = (layoutAt s).low + 144#64)
    (dest : l.destination = (layoutAt s).low + 288#64) :
    AddRegions (layoutAt s) 288 (addStack s) l :=
  ⟨g,by decide,by change 288 + 144 + 96 ≤ 528;decide,
    g.extent 1312 1328 (by change 1312 + 1328 ≤ 3168;decide),
    g.subset 1312 1328 0 2640 (by decide) (by decide) (by change 0 + 2640 ≤ 3168;decide),
    first,second,dest⟩

end Crypto.BlsAggregateKeys.ARM64
