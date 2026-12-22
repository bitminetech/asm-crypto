import Proofs.Secp256k1Sign.ARMArgReplay
import Proofs.Secp256k1Sign.ARMCalls
import Proofs.Secp256k1Sign.WorkspaceGrants

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def scalarSetup (j : Fin 9) (s : State) := runDecoded (args (scalarAt j)) s
def scalarEntry (os : SignImage.ARM64.System) (j : Fin 9) (s : State) := enter os (scalarSite16 j) (scalarSetup j s)
def scalarEvents (os : SignImage.ARM64.System) (j : Fin 9) (s : State) :=
  decodedEvents (args (scalarAt j)) s ++ decodedEvents [transfer os (scalarSite16 j)] (scalarSetup j s)

structure ScalarAccess (os : SignImage.ARM64.System) (base : BitVec 64) (j : Fin 9) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (argsOffset j)
  code : (program os base ()).CodeLoaded s.mem
  live : s.status = .Running

attribute [local irreducible] runDecoded decodedEvents

variable {os base j s}

theorem ScalarAccess.setup (_h : ScalarAccess os base j s) :
    ScalarPrepared (scalarAt j) s (scalarSetup j s) :=
  args_effect _ _

theorem ScalarAccess.site_pc (h : ScalarAccess os base j s) :
    (scalarSetup j s).pc = base + BitVec.ofNat 64 (site (scalarSite16 j)) := by
  rw [h.setup.pc,h.pc,BitVec.add_assoc]
  rw [← BitVec.ofNat_add,(args_bytes os j).2.1]

theorem ScalarAccess.called (h : ScalarAccess os base j s) :
    Entered os (scalarSite16 j) base (scalarSetup j s) (scalarEntry os j s) :=
  transfer_effect os _ h.site_pc

theorem scalar_replay (h : ScalarAccess os base j s) :
    LinkedExecution (program os base) s (scalarEvents os j s) (scalarEntry os j s) := by
  have front := args_replay j h.pc h.code h.live
  exact front.append (transfer_replay os _ h.site_pc (h.setup.live.trans h.live) (front.keeps_code h.code))

theorem scalar_public {t} (h : ScalarAccess os base j s)
    (g : ScalarAccess os base j t) (same : s.sp = t.sp) :
    scalarEvents os j s = scalarEvents os j t := by
  have before := args_public (scalarAt j) (h.pc.trans g.pc.symm) same
  have call := transfer_public os (scalarSite16 j) (h.site_pc.trans g.site_pc.symm)
    (h.setup.stack.trans (same.trans g.setup.stack.symm))
  rw [scalarEvents,scalarEvents,before,call]

end Crypto.Secp256k1.Sign.ARM64
