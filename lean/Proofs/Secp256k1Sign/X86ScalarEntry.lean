import Proofs.Secp256k1Sign.X86ArgReplay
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

def scalarSetup (j : Fin 9) (s : Cpu) := runOps (args (scalarAt j)) s
def scalarEntry (os : SignImage.X86_64.System) (j : Fin 9) (s : Cpu) := enter os (scalarSite16 j) (scalarSetup j s)
def scalarEvents (os : SignImage.X86_64.System) (j : Fin 9) (s : Cpu) :=
  parentTrace (args (scalarAt j)) s ++ parentTrace [transfer os (scalarSite16 j)] (scalarSetup j s)

structure ScalarAccess (os : SignImage.X86_64.System) (base : BitVec 64) (auth : Authority) (j : Fin 9) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (argsOffset j)
  code : BoundCode os base auth s
  live : s.ms = none
  canonicalTarget : canonical (base + destination os (armX86Operation (scalarSite16 j))) = true
  push : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ auth.writable p

attribute [local irreducible] runOps parentTrace

variable {os base auth j s}

theorem ScalarAccess.setup (h : ScalarAccess os base auth j s) :
    ScalarPrepared (scalarAt j) s (scalarSetup j s) :=
  args_effect _ _ h.live

theorem ScalarAccess.site_pc (h : ScalarAccess os base auth j s) :
    (scalarSetup j s).rip = base + BitVec.ofNat 64 (site (scalarSite16 j)) := by
  rw [h.setup.pc,h.pc,BitVec.add_assoc]
  rw [← BitVec.ofNat_add,(args_bytes os j).2.1]

theorem ScalarAccess.dst (h : ScalarAccess os base auth j s) :
    canonical (base + destination os (armX86Operation (scalarSite16 j))) = true := by
  exact h.canonicalTarget

theorem ScalarAccess.called (h : ScalarAccess os base auth j s) :
    Entered os (scalarSite16 j) base (scalarSetup j s) (scalarEntry os j s) :=
  transfer_effect os _ h.site_pc h.setup.live h.dst

theorem scalar_replay (h : ScalarAccess os base auth j s) :
    LinkedReplay (family os base) auth s (scalarEvents os j s) (scalarEntry os j s) := by
  have front := args_replay j h.pc h.code h.live
  have loaded := front.keeps_code ⟨h.code.rights.code,h.code.rights.separate⟩ h.code.loaded
  exact front.append (transfer_replay (s := scalarSetup j s) os _ h.site_pc h.setup.live h.dst
    ⟨loaded,h.code.rights⟩ (by rw [(h.setup.saved .rsp (by decide) (by decide) (by decide) (by decide))];exact h.push))

theorem scalar_public {auth' t} (h : ScalarAccess os base auth j s)
    (g : ScalarAccess os base auth' j t) (same : s.regs.get .rsp = t.regs.get .rsp) :
    scalarEvents os j s = scalarEvents os j t := by
  have before := args_public (scalarAt j) (h.pc.trans g.pc.symm) h.live g.live
  have call := transfer_public os (scalarSite16 j) (h.site_pc.trans g.site_pc.symm)
    ((h.setup.saved .rsp (by decide) (by decide) (by decide) (by decide)).trans (same.trans (g.setup.saved .rsp (by decide) (by decide) (by decide) (by decide)).symm))
  rw [scalarEvents,scalarEvents,before,call]

end Crypto.Secp256k1.Sign.X86_64
