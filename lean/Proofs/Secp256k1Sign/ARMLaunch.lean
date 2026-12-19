import Proofs.Secp256k1Sign.ARMMacFinish

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def scheduled (j : MacIndex) (s : State) := runDecoded (setupMac (macKind j)) s
def macEntry (os : SignImage.ARM64.System) (j : MacIndex) (s : State) := enter os (macSite j) (scheduled j s)
def launchEvents (os : SignImage.ARM64.System) (j : MacIndex) (s : State) :=
  decodedEvents (setupMac (macKind j)) s ++ decodedEvents [transfer os (macSite j)] (scheduled j s)

structure LaunchAccess (os : SignImage.ARM64.System) (base : BitVec 64) (j : MacIndex) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (setupOffset j)
  writes : MacWrites s
  code : (program os base ()).CodeLoaded s.mem
  live : s.status = .Running

attribute [local irreducible] runDecoded decodedEvents

variable {os base j s}

theorem LaunchAccess.setup (h : LaunchAccess os base j s) :
    MacPrepared (macKind j) s (scheduled j s) :=
  setup_mac_effect _ _ h.writes

theorem LaunchAccess.site_pc (h : LaunchAccess os base j s) :
    (scheduled j s).pc = base + BitVec.ofNat 64 (site (macSite j)) := by
  rw [h.setup.pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add,(setup_mac_bytes os j).2.2]

theorem LaunchAccess.called (h : LaunchAccess os base j s) :
    Entered os (macSite j) base (scheduled j s) (macEntry os j s) :=
  transfer_effect os _ h.site_pc

theorem launch_replay (h : LaunchAccess os base j s) :
    LinkedExecution (program os base) s (launchEvents os j s) (macEntry os j s) := by
  have front := setup_mac_replay j h.pc h.code h.live h.writes
  exact front.append (transfer_replay os _ h.site_pc (h.setup.live.trans h.live) (front.keeps_code h.code))

theorem launch_public {t} (h : LaunchAccess os base j s)
    (g : LaunchAccess os base j t) (same : s.sp = t.sp) :
    launchEvents os j s = launchEvents os j t := by
  have before := setup_mac_public (macKind j) (h.pc.trans g.pc.symm) same h.writes g.writes
  have call := transfer_public os (macSite j) (h.site_pc.trans g.site_pc.symm)
    (h.setup.stack.trans (same.trans g.setup.stack.symm))
  rw [launchEvents,launchEvents,before,call]

end Crypto.Secp256k1.Sign.ARM64
