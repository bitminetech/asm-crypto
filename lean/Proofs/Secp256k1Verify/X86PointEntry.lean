import Proofs.Secp256k1Verify.X86PointArgs
import Proofs.Secp256k1Verify.X86Calls
import Proofs.Secp256k1Verify.WorkspaceGrants

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open ECDH.X86_64 (parentTrace DataGrants)
open Crypto.ChaCha20.X86_64 renaming execute → runOps

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def pointSetup (j : Stage) (s : Cpu) := runOps (pointArgs j) s
def pointEntry (j : Stage) (s : Cpu) := enter (pointSite j) (pointSetup j s)
def pointEvents (j : Stage) (s : Cpu) :=
  parentTrace (pointArgs j) s ++ parentTrace [transfer (pointSite j)] (pointSetup j s)

structure PointAccess (base : BitVec 64) (auth : Authority) (j : Stage) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (pointOffset j)
  code : BoundCode base auth s
  live : s.ms = none
  canonicalTarget : canonical (base + destination (operation (pointSite j))) = true
  push : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ auth.writable p

attribute [local irreducible] runOps parentTrace

variable {base auth j s}

theorem PointAccess.setup (h : PointAccess base auth j s) :
    PointPrepared j s (pointSetup j s) :=
  point_effect_args _ _ h.live

theorem PointAccess.site_pc (h : PointAccess base auth j s) :
    (pointSetup j s).rip = base + BitVec.ofNat 64 (site (pointSite j)) := by
  rw [h.setup.pc,h.pc,BitVec.add_assoc]
  cases j <;> rfl

theorem PointAccess.dst (h : PointAccess base auth j s) :
    canonical (base + destination (operation (pointSite j))) = true := by
  exact h.canonicalTarget

theorem PointAccess.called (h : PointAccess base auth j s) :
    Entered (pointSite j) base (pointSetup j s) (pointEntry j s) :=
  transfer_effect _ h.site_pc h.setup.live h.dst

theorem point_replay (h : PointAccess base auth j s) :
    LinkedReplay (family base) auth s (pointEvents j s) (pointEntry j s) := by
  have front := point_args_replay j h.pc h.code h.live
  have loaded := front.keeps_code ⟨h.code.rights.code,h.code.rights.separate⟩ h.code.loaded
  exact front.append (transfer_replay (s := pointSetup j s) _ h.site_pc h.setup.live h.dst
    ⟨loaded,h.code.rights⟩ (by rw [(h.setup.saved .rsp (by decide) (by decide) (by decide) (by decide))];exact h.push))

theorem point_public {auth' t} (h : PointAccess base auth j s)
    (g : PointAccess base auth' j t) (same : s.regs.get .rsp = t.regs.get .rsp) :
    pointEvents j s = pointEvents j t := by
  have before := point_args_public j (h.pc.trans g.pc.symm) h.live g.live
  have call := transfer_public (pointSite j) (h.site_pc.trans g.site_pc.symm)
    ((h.setup.saved .rsp (by decide) (by decide) (by decide) (by decide)).trans (same.trans (g.setup.saved .rsp (by decide) (by decide) (by decide) (by decide)).symm))
  rw [pointEvents,pointEvents,before,call]

end Crypto.Secp256k1.Verify.X86_64
