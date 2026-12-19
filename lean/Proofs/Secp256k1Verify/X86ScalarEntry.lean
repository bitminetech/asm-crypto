import Proofs.Secp256k1Verify.X86ArgReplay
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

def scalarSetup (j : Fin 8) (s : Cpu) := runOps (args (scalarAt j)) s
def scalarEntry (j : Fin 8) (s : Cpu) := enter (scalarSite j) (scalarSetup j s)
def scalarEvents (j : Fin 8) (s : Cpu) :=
  parentTrace (args (scalarAt j)) s ++ parentTrace [transfer (scalarSite j)] (scalarSetup j s)

structure ScalarAccess (base : BitVec 64) (auth : Authority) (j : Fin 8) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (argsOffset j)
  code : BoundCode base auth s
  live : s.ms = none
  canonicalTarget : canonical (base + destination (operation (scalarSite j))) = true
  push : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ auth.writable p

attribute [local irreducible] runOps parentTrace

variable {base auth j s}

theorem ScalarAccess.setup (h : ScalarAccess base auth j s) :
    ScalarPrepared (scalarAt j) s (scalarSetup j s) :=
  args_effect _ _ h.live

theorem ScalarAccess.site_pc (h : ScalarAccess base auth j s) :
    (scalarSetup j s).rip = base + BitVec.ofNat 64 (site (scalarSite j)) := by
  rw [h.setup.pc,h.pc,BitVec.add_assoc]
  rw [← BitVec.ofNat_add,(args_bytes j).2.1]

theorem ScalarAccess.dst (h : ScalarAccess base auth j s) :
    canonical (base + destination (operation (scalarSite j))) = true := by
  exact h.canonicalTarget

theorem ScalarAccess.called (h : ScalarAccess base auth j s) :
    Entered (scalarSite j) base (scalarSetup j s) (scalarEntry j s) :=
  transfer_effect _ h.site_pc h.setup.live h.dst

theorem scalar_replay (h : ScalarAccess base auth j s) :
    LinkedReplay (family base) auth s (scalarEvents j s) (scalarEntry j s) := by
  have front := args_replay j h.pc h.code h.live
  have loaded := front.keeps_code ⟨h.code.rights.code,h.code.rights.separate⟩ h.code.loaded
  exact front.append (transfer_replay (s := scalarSetup j s) _ h.site_pc h.setup.live h.dst
    ⟨loaded,h.code.rights⟩ (by rw [(h.setup.saved .rsp (by decide) (by decide) (by decide) (by decide))];exact h.push))

theorem scalar_public {auth' t} (h : ScalarAccess base auth j s)
    (g : ScalarAccess base auth' j t) (same : s.regs.get .rsp = t.regs.get .rsp) :
    scalarEvents j s = scalarEvents j t := by
  have before := args_public (scalarAt j) (h.pc.trans g.pc.symm) h.live g.live
  have call := transfer_public (scalarSite j) (h.site_pc.trans g.site_pc.symm)
    ((h.setup.saved .rsp (by decide) (by decide) (by decide) (by decide)).trans (same.trans (g.setup.saved .rsp (by decide) (by decide) (by decide) (by decide)).symm))
  rw [scalarEvents,scalarEvents,before,call]

end Crypto.Secp256k1.Verify.X86_64
