import Proofs.Secp256k1Sign.X86PointArgs
import Proofs.Secp256k1Sign.X86Calls
import Proofs.Secp256k1Sign.WorkspaceGrants

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open ECDH.X86_64 (parentTrace DataGrants)
open Crypto.ChaCha20.X86_64 renaming execute → runOps

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def pointSetup (j : Bool) (s : Cpu) := runOps (pointArgs j) s
def pointEntry (os : SignImage.X86_64.System) (j : Bool) (s : Cpu) := enter os (pointSite j) (pointSetup j s)
def pointEvents (os : SignImage.X86_64.System) (j : Bool) (s : Cpu) :=
  parentTrace (pointArgs j) s ++ parentTrace [transfer os (pointSite j)] (pointSetup j s)

structure PointAccess (os : SignImage.X86_64.System) (base : BitVec 64) (auth : Authority) (j : Bool) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (pointOffset j)
  code : BoundCode os base auth s
  live : s.ms = none
  canonicalTarget : canonical (base + destination os (armX86Operation (pointSite j))) = true
  push : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ auth.writable p

attribute [local irreducible] runOps parentTrace

variable {os base auth j s}

theorem PointAccess.setup (h : PointAccess os base auth j s) :
    PointPrepared j s (pointSetup j s) :=
  point_effect_args _ _ h.live

theorem PointAccess.site_pc (h : PointAccess os base auth j s) :
    (pointSetup j s).rip = base + BitVec.ofNat 64 (site (pointSite j)) := by
  rw [h.setup.pc,h.pc,BitVec.add_assoc]
  cases j <;> rfl

theorem PointAccess.dst (h : PointAccess os base auth j s) :
    canonical (base + destination os (armX86Operation (pointSite j))) = true := by
  exact h.canonicalTarget

theorem PointAccess.called (h : PointAccess os base auth j s) :
    Entered os (pointSite j) base (pointSetup j s) (pointEntry os j s) :=
  transfer_effect os _ h.site_pc h.setup.live h.dst

theorem point_replay (h : PointAccess os base auth j s) :
    LinkedReplay (family os base) auth s (pointEvents os j s) (pointEntry os j s) := by
  have front := point_args_replay j h.pc h.code h.live
  have loaded := front.keeps_code ⟨h.code.rights.code,h.code.rights.separate⟩ h.code.loaded
  exact front.append (transfer_replay (s := pointSetup j s) os _ h.site_pc h.setup.live h.dst
    ⟨loaded,h.code.rights⟩ (by rw [(h.setup.saved .rsp (by decide) (by decide) (by decide) (by decide))];exact h.push))

theorem point_public {auth' t} (h : PointAccess os base auth j s)
    (g : PointAccess os base auth' j t) (same : s.regs.get .rsp = t.regs.get .rsp) :
    pointEvents os j s = pointEvents os j t := by
  have before := point_args_public j (h.pc.trans g.pc.symm) h.live g.live
  have call := transfer_public os (pointSite j) (h.site_pc.trans g.site_pc.symm)
    ((h.setup.saved .rsp (by decide) (by decide) (by decide) (by decide)).trans (same.trans (g.setup.saved .rsp (by decide) (by decide) (by decide) (by decide)).symm))
  rw [pointEvents,pointEvents,before,call]

end Crypto.Secp256k1.Sign.X86_64
