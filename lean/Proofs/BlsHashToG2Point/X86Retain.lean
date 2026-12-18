import Proofs.BlsHashToG2Point.X86Resume
import Proofs.BlsHashToG2Point.Access

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]
variable {l : Layout} {base : Val} {auth : Authority} {s t : Cpu} {e : List Event}

theorem Route.outside (room : Room l (s.regs.get .rsp) 2744) (path : Route l base auth s e t)
    (p : Val) (work : ¬l.work.Contains p)
    (stk : ¬(HMACSHA256.stackRegion (s.regs.get .rsp) 2744).Contains p) :
    t.mem.read p = s.mem.read p := by
  have h := path.frame room p work stk
  change some (none,t.mem.read p) = some (none,s.mem.read p) at h
  exact congrArg Prod.snd (Option.some.inj h)

#print axioms Route.outside

end Crypto.BlsHashToG2Point.X86_64.Stages
