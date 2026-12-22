import Proofs.Secp256k1Verify.RISCVArgReplay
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

def scalarSetup (j : Fin 8) (s : CPU) := runOps (args (scalarAt j)) s
def scalarEntry (j : Fin 8) (s : CPU) := enter (scalarSite j) (scalarSetup j s)
def scalarEvents (j : Fin 8) (s : CPU) :=
  observations (args (scalarAt j)) s ++ observations [transfer (scalarSite j)] (scalarSetup j s)

structure ScalarAccess (base : BitVec 64) (j : Fin 8) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (argsOffset j)
  code : Loaded (program base) s.mem
  exec : CodeGrants VerifyImage.RISCV64.instructions base s

attribute [local irreducible] runOps observations

variable {base j s}

theorem ScalarAccess.setup (_h : ScalarAccess base j s) :
    ScalarPrepared (scalarAt j) s (scalarSetup j s) :=
  args_effect _ _

theorem ScalarAccess.site_pc (h : ScalarAccess base j s) :
    (scalarSetup j s).pc = base + BitVec.ofNat 64 (site (scalarSite j)) := by
  rw [h.setup.pc,h.pc,BitVec.add_assoc]
  rw [← BitVec.ofNat_add,(args_bytes j).2.1]

theorem ScalarAccess.called (h : ScalarAccess base j s) :
    Entered (scalarSite j) base (scalarSetup j s) (scalarEntry j s) :=
  transfer_effect _ h.site_pc

theorem scalar_replay (h : ScalarAccess base j s) :
    Replay (program base) s (scalarEvents j s) (scalarEntry j s) := by
  have front := args_replay j h.pc h.code h.exec
  exact front.append (transfer_replay _ h.site_pc (front.keeps_code h.code)
    (front.keeps_exec (r := ()) h.exec))

theorem scalar_public {t} (h : ScalarAccess base j s)
    (g : ScalarAccess base j t) :
    scalarEvents j s = scalarEvents j t := by
  have before := args_public (scalarAt j) (h.pc.trans g.pc.symm)
  have call := transfer_public (scalarSite j) (h.site_pc.trans g.site_pc.symm)
  rw [scalarEvents,scalarEvents,before,call]

end Crypto.Secp256k1.Verify.RISCV64
