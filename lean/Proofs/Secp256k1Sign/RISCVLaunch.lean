import Proofs.Secp256k1Sign.RISCVMacFinish

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op observations DataGrants)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

def scheduled (j : MacIndex) (s : CPU) := runOps (setupMac (macKind j)) s
def macEntry (j : MacIndex) (s : CPU) := enter (macSite j) (scheduled j s)
def launchEvents (j : MacIndex) (s : CPU) :=
  observations (setupMac (macKind j)) s ++ observations [transfer (macSite j)] (scheduled j s)

structure LaunchAccess (base : BitVec 64) (j : MacIndex) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (setupOffset j)
  writes : MacWrites s
  code : Loaded (program base) s.mem
  exec : CodeGrants SignImage.RISCV64.instructions base s

attribute [local irreducible] runOps observations

variable {base j s}

theorem LaunchAccess.setup (_h : LaunchAccess base j s) :
    MacPrepared (macKind j) s (scheduled j s) :=
  setup_mac_effect _ _

theorem LaunchAccess.site_pc (h : LaunchAccess base j s) :
    (scheduled j s).pc = base + BitVec.ofNat 64 (site (macSite j)) := by
  rw [h.setup.pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add,(setup_mac_bytes j).2.2]

theorem LaunchAccess.called (h : LaunchAccess base j s) :
    Entered (macSite j) base (scheduled j s) (macEntry j s) :=
  transfer_effect _ h.site_pc

theorem launch_replay (h : LaunchAccess base j s) :
    Replay (program base) s (launchEvents j s) (macEntry j s) := by
  have front := setup_mac_replay j h.pc h.code h.exec h.writes
  exact front.append (transfer_replay _ h.site_pc (front.keeps_code h.code)
    (front.keeps_exec (r := ()) h.exec))

theorem launch_public {t} (h : LaunchAccess base j s)
    (g : LaunchAccess base j t) (same : s.reg 2 = t.reg 2) :
    launchEvents j s = launchEvents j t := by
  have before := setup_mac_public (macKind j) (h.pc.trans g.pc.symm) same
  have call := transfer_public (macSite j) (h.site_pc.trans g.site_pc.symm)
  rw [launchEvents,launchEvents,before,call]

end Crypto.Secp256k1.Sign.RISCV64
