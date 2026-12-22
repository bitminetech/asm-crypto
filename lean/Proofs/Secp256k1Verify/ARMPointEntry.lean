import Proofs.Secp256k1Verify.ARMPointArgs
import Proofs.Secp256k1Verify.ARMCalls
import Proofs.Secp256k1Verify.WorkspaceGrants

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def pointSetup (j : Stage) (s : State) := runDecoded (pointArgs j) s
def pointEntry (j : Stage) (s : State) := enter (pointSite j) (pointSetup j s)
def pointEvents (j : Stage) (s : State) :=
  decodedEvents (pointArgs j) s ++ decodedEvents [transfer (pointSite j)] (pointSetup j s)

structure PointAccess (base : BitVec 64) (j : Stage) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (pointOffset j)
  code : (program base ()).CodeLoaded s.mem
  live : s.status = .Running

attribute [local irreducible] runDecoded decodedEvents

variable {base j s}

theorem PointAccess.setup (_h : PointAccess base j s) :
    PointPrepared j s (pointSetup j s) :=
  point_effect_args _ _

theorem PointAccess.site_pc (h : PointAccess base j s) :
    (pointSetup j s).pc = base + BitVec.ofNat 64 (site (pointSite j)) := by
  rw [h.setup.pc,h.pc,BitVec.add_assoc]
  cases j <;> rfl

theorem PointAccess.called (h : PointAccess base j s) :
    Entered (pointSite j) base (pointSetup j s) (pointEntry j s) :=
  transfer_effect _ h.site_pc

theorem point_replay (h : PointAccess base j s) :
    LinkedExecution (program base) s (pointEvents j s) (pointEntry j s) := by
  have front := point_args_replay j h.pc h.code h.live
  exact front.append (transfer_replay _ h.site_pc (h.setup.live.trans h.live) (front.keeps_code h.code))

theorem point_public {t} (h : PointAccess base j s)
    (g : PointAccess base j t) (same : s.sp = t.sp) :
    pointEvents j s = pointEvents j t := by
  have before := point_args_public j (h.pc.trans g.pc.symm) same
  have call := transfer_public (pointSite j) (h.site_pc.trans g.site_pc.symm)
    (h.setup.stack.trans (same.trans g.setup.stack.symm))
  rw [pointEvents,pointEvents,before,call]

end Crypto.Secp256k1.Verify.ARM64
