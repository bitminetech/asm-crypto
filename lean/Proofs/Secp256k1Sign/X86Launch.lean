import Proofs.Secp256k1Sign.X86MacFinish

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open ECDH.X86_64 (parentTrace DataGrants)
open Crypto.ChaCha20.X86_64 renaming execute → runOps

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def scheduled (j : MacIndex) (s : Cpu) := runOps (setupMac (macKind j)) s
def macEntry (os : SignImage.X86_64.System) (j : MacIndex) (s : Cpu) := enter os (macSite j) (scheduled j s)
def launchEvents (os : SignImage.X86_64.System) (j : MacIndex) (s : Cpu) :=
  parentTrace (setupMac (macKind j)) s ++ parentTrace [transfer os (macSite j)] (scheduled j s)

structure LaunchAccess (os : SignImage.X86_64.System) (base : BitVec 64) (auth : Authority) (j : MacIndex) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (setupOffset j)
  writes : MacWrites auth s
  code : BoundCode os base auth s
  live : s.ms = none
  canonicalTarget : canonical (base + destination os .mac) = true
  push : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ auth.writable p

attribute [local irreducible] runOps parentTrace

variable {os base auth j s}

theorem LaunchAccess.setup (h : LaunchAccess os base auth j s) :
    MacPrepared (macKind j) s (scheduled j s) :=
  setup_mac_effect _ _ h.live

theorem LaunchAccess.site_pc (h : LaunchAccess os base auth j s) :
    (scheduled j s).rip = base + BitVec.ofNat 64 (site (macSite j)) := by
  rw [h.setup.pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add,(setup_mac_bytes os j).2.2]

theorem LaunchAccess.dst (h : LaunchAccess os base auth j s) :
    canonical (base + destination os (armX86Operation (macSite j))) = true := by
  rw [(save_tag_bytes os j).2.2]
  exact h.canonicalTarget

theorem LaunchAccess.called (h : LaunchAccess os base auth j s) :
    Entered os (macSite j) base (scheduled j s) (macEntry os j s) :=
  transfer_effect os _ h.site_pc h.setup.live h.dst

theorem launch_replay (h : LaunchAccess os base auth j s) :
    LinkedReplay (family os base) auth s (launchEvents os j s) (macEntry os j s) := by
  have front := setup_mac_replay j h.pc h.code h.live h.writes
  have loaded := front.keeps_code ⟨h.code.rights.code,h.code.rights.separate⟩ h.code.loaded
  exact front.append (transfer_replay (s := scheduled j s) os _ h.site_pc h.setup.live h.dst
    ⟨loaded,h.code.rights⟩ (by rw [h.setup.stack];exact h.push))

theorem launch_public {auth' t} (h : LaunchAccess os base auth j s)
    (g : LaunchAccess os base auth' j t) (same : s.regs.get .rsp = t.regs.get .rsp) :
    launchEvents os j s = launchEvents os j t := by
  have before := setup_mac_public (macKind j) (h.pc.trans g.pc.symm) same h.live g.live
  have call := transfer_public os (macSite j) (h.site_pc.trans g.site_pc.symm)
    (h.setup.stack.trans (same.trans g.setup.stack.symm))
  rw [launchEvents,launchEvents,before,call]

end Crypto.Secp256k1.Sign.X86_64
