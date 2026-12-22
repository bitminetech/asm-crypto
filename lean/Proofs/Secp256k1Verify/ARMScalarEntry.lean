import Proofs.Secp256k1Verify.ARMArgReplay
import Proofs.Secp256k1Verify.ARMCalls
import Proofs.Secp256k1Verify.WorkspaceGrants

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def scalarSetup (j : Fin 8) (s : State) := runDecoded (args (scalarAt j)) s
def scalarEntry (j : Fin 8) (s : State) := enter (scalarSite j) (scalarSetup j s)
def scalarEvents (j : Fin 8) (s : State) :=
  decodedEvents (args (scalarAt j)) s ++ decodedEvents [transfer (scalarSite j)] (scalarSetup j s)

structure ScalarAccess (base : BitVec 64) (j : Fin 8) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (argsOffset j)
  code : (program base ()).CodeLoaded s.mem
  live : s.status = .Running

attribute [local irreducible] runDecoded decodedEvents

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
    LinkedExecution (program base) s (scalarEvents j s) (scalarEntry j s) := by
  have front := args_replay j h.pc h.code h.live
  exact front.append (transfer_replay _ h.site_pc (h.setup.live.trans h.live) (front.keeps_code h.code))

theorem scalar_public {t} (h : ScalarAccess base j s)
    (g : ScalarAccess base j t) (same : s.sp = t.sp) :
    scalarEvents j s = scalarEvents j t := by
  have before := args_public (scalarAt j) (h.pc.trans g.pc.symm) same
  have call := transfer_public (scalarSite j) (h.site_pc.trans g.site_pc.symm)
    (h.setup.stack.trans (same.trans g.setup.stack.symm))
  rw [scalarEvents,scalarEvents,before,call]

end Crypto.Secp256k1.Verify.ARM64
