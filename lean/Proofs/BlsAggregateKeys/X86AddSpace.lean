import Proofs.BlsAggregateKeys.AddRegions
import Proofs.BlsAggregateKeys.X86Saved

namespace Crypto.BlsAggregateKeys.X86_64
open X86
open Crypto.BlsG1AddAffine (Layout)
open Crypto.Baseline (Region)

theorem add_regions (s : Cpu) (g : (layoutAt s).Good) (l : Layout)
    (first : l.first = (layoutAt s).low) (second : l.second = (layoutAt s).low + 144#64)
    (dest : l.destination = (layoutAt s).low + 288#64) :
    AddRegions (layoutAt s) 288 (addStack s) l :=
  ⟨g,by decide,by change 288 + 144 + 48 ≤ 488;decide,
    g.extent 1216 1296 (by change 1216 + 1296 ≤ 3000;decide),
    g.subset 1216 1296 0 2512 (by decide) (by decide) (by change 0 + 2512 ≤ 3000;decide),
    first,second,dest⟩

end Crypto.BlsAggregateKeys.X86_64
