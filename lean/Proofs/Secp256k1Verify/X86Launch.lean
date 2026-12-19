import Proofs.Secp256k1Verify.X86LiftArgs

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)

def liftBase (base : BitVec 64) := base + destination (operation 0)
def liftStart (s : Cpu) := enter 0 (pointed s)
def entrance (s : Cpu) :=
  (parentTrace saveCode s ++ parentTrace pointers (framed s)) ++ parentTrace [transfer 0] (pointed s)

structure Launch (base : BitVec 64) (a : Authority) (s : Cpu) : Prop where
  initial : Initial base a s
  image : BoundCode base a s
  target : canonical (liftBase base) = true
  push : DataPermitted a ⟨true,s.regs.get .rsp - 888#64 - 8#64,8⟩

attribute [local irreducible] runOps parentTrace framed enter
variable {base a s}

theorem Launch.called (h : Launch base a s) : Entered 0 base (pointed s) (liftStart s) :=
  transfer_effect 0 (pointed_effect h.initial).pc (pointed_effect h.initial).live h.target

theorem Launch.replay (h : Launch base a s) : LinkedReplay (family base) a s (entrance s) (liftStart s) := by
  have front := opening_replay h.initial h.image
  have p := pointed_effect h.initial
  have pc : (framed s).rip = base + 17#64 := by
    rw [(framed_effect s h.initial.live).pc,h.initial.pc]
  have mid : LinkedReplay (family base) a (framed s) (parentTrace pointers (framed s)) (pointed s) := by
    refine fragment_replay pointers_checked pc (front.keeps_code
      ⟨h.image.rights.code,h.image.rights.separate⟩ h.image.loaded) h.image.rights ?_ p.live
    exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have start := front.append mid
  apply start.append
  refine transfer_replay 0 p.pc p.live h.target ⟨start.keeps_code
    ⟨h.image.rights.code,h.image.rights.separate⟩ h.image.loaded,h.image.rights⟩ ?_
  rw [p.stack]
  exact h.push

theorem Launch.public {b t} (h : Launch base a s) (g : Launch base b t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) : entrance s = entrance t := by
  have p := pointed_effect h.initial
  have q := pointed_effect g.initial
  have pc := h.initial.pc.trans g.initial.pc.symm
  have one := save_public pc stack h.initial.live g.initial.live
  have f := framed_effect s h.initial.live
  have z := framed_effect t g.initial.live
  have two := pointers_public (f.pc.trans (by rw [z.pc,pc])) f.live z.live
  have three := transfer_public 0 (p.pc.trans q.pc.symm) (by rw [p.stack,q.stack,stack])
  rw [entrance,entrance,one,two,three]

theorem entrance_cost (s : Cpu) : 0 < (entrance s).length ∧ (entrance s).length ≤ 24 := by
  simp only [entrance,List.length_append,ECDH.X86_64.parent_trace_length]
  decide +kernel

end Crypto.Secp256k1.Verify.X86_64
