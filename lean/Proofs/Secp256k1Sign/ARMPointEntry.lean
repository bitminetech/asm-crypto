import Proofs.Secp256k1Sign.ARMPointArgs
import Proofs.Secp256k1Sign.ARMCalls
import Proofs.Secp256k1Sign.WorkspaceGrants

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def pointSetup (j : Bool) (s : State) := runDecoded (pointArgs j) s
def pointEntry (os : SignImage.ARM64.System) (j : Bool) (s : State) := enter os (pointSite j) (pointSetup j s)
def pointEvents (os : SignImage.ARM64.System) (j : Bool) (s : State) :=
  decodedEvents (pointArgs j) s ++ decodedEvents [transfer os (pointSite j)] (pointSetup j s)

structure PointAccess (os : SignImage.ARM64.System) (base : BitVec 64) (j : Bool) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (pointOffset j)
  code : (program os base ()).CodeLoaded s.mem
  live : s.status = .Running

attribute [local irreducible] runDecoded decodedEvents

variable {os base j s}

theorem PointAccess.setup (_h : PointAccess os base j s) :
    PointPrepared j s (pointSetup j s) :=
  point_effect_args _ _

theorem PointAccess.site_pc (h : PointAccess os base j s) :
    (pointSetup j s).pc = base + BitVec.ofNat 64 (site (pointSite j)) := by
  rw [h.setup.pc,h.pc,BitVec.add_assoc]
  cases j <;> rfl

theorem PointAccess.called (h : PointAccess os base j s) :
    Entered os (pointSite j) base (pointSetup j s) (pointEntry os j s) :=
  transfer_effect os _ h.site_pc

theorem point_replay (h : PointAccess os base j s) :
    LinkedExecution (program os base) s (pointEvents os j s) (pointEntry os j s) := by
  have front := point_args_replay j h.pc h.code h.live
  exact front.append (transfer_replay os _ h.site_pc (h.setup.live.trans h.live) (front.keeps_code h.code))

theorem point_public {t} (h : PointAccess os base j s)
    (g : PointAccess os base j t) (same : s.sp = t.sp) :
    pointEvents os j s = pointEvents os j t := by
  have before := point_args_public j (h.pc.trans g.pc.symm) same
  have call := transfer_public os (pointSite j) (h.site_pc.trans g.site_pc.symm)
    (h.setup.stack.trans (same.trans g.setup.stack.symm))
  rw [pointEvents,pointEvents,before,call]

end Crypto.Secp256k1.Sign.ARM64
