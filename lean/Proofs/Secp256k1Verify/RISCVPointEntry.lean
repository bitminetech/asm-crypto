import Proofs.Secp256k1Verify.RISCVPointArgs
import Proofs.Secp256k1Verify.RISCVCalls
import Proofs.Secp256k1Verify.WorkspaceGrants

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op observations DataGrants)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

def pointSetup (j : Stage) (s : CPU) := runOps (pointArgs j) s
def pointEntry (j : Stage) (s : CPU) := enter (pointSite j) (pointSetup j s)
def pointEvents (j : Stage) (s : CPU) :=
  observations (pointArgs j) s ++ observations [transfer (pointSite j)] (pointSetup j s)

structure PointAccess (base : BitVec 64) (j : Stage) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (pointOffset j)
  code : Loaded (program base) s.mem
  exec : CodeGrants VerifyImage.RISCV64.instructions base s

attribute [local irreducible] runOps observations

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
    Replay (program base) s (pointEvents j s) (pointEntry j s) := by
  have front := point_args_replay j h.pc h.code h.exec
  exact front.append (transfer_replay _ h.site_pc (front.keeps_code h.code)
    (front.keeps_exec (r := ()) h.exec))

theorem point_public {t} (h : PointAccess base j s)
    (g : PointAccess base j t) :
    pointEvents j s = pointEvents j t := by
  have before := point_args_public j (h.pc.trans g.pc.symm)
  have call := transfer_public (pointSite j) (h.site_pc.trans g.site_pc.symm)
  rw [pointEvents,pointEvents,before,call]

end Crypto.Secp256k1.Verify.RISCV64
