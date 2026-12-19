import Proofs.Secp256k1Verify.X86Publish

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

theorem opening_replay {base a s} (c : Initial base a s)
    (image : BoundCode base a s) :
    LinkedReplay (family base) a s (parentTrace saveCode s) (framed s) := by
  exact fragment_replay opening_checked (by rw [c.pc]; exact (BitVec.add_zero base).symm) image.loaded image.rights
    (save_grants c) (framed_effect _ c.live).live

structure ReturnFrame (base : BitVec 64) (a : Authority) (s u : Cpu) : Prop where
  initial : Initial base a s
  stack : u.regs.get .rsp = s.regs.get .rsp - 888#64
  live : u.ms = none
  kept : Spills (byteView (framed s).mem) (byteView u.mem) (spills s).base (s.regs.get .rcx) 56
  image : BoundCode base a u

structure StoreReady (base : BitVec 64) (a : Authority) (s u : Cpu) : Prop extends ReturnFrame base a s u where
  pc : u.rip = base + 1107#64
  out : u.regs.get .rbx = s.regs.get .rcx
  write : DataPermitted a ⟨true,u.regs.get .rbx,8⟩

variable {base a s u}

attribute [local irreducible] runOps parentTrace

theorem ReturnFrame.restored (h : ReturnFrame base a s u) : Restored s u (runOps restoreCode u) :=
  restore_effect h.initial h.stack h.live h.kept

theorem ReturnFrame.replay (h : ReturnFrame base a s u) (pc : u.rip = base + 1115#64) :
    LinkedReplay (family base) a u (parentTrace restoreCode u) (runOps restoreCode u) := by
  exact fragment_replay closing_checked pc h.image.loaded h.image.rights
    (restore_grants h.initial h.live h.stack) h.restored.live

theorem StoreReady.done (h : StoreReady base a s u) : Written u (runOps publish u) :=
  publish_effect h.live

theorem StoreReady.replay (h : StoreReady base a s u) :
    LinkedReplay (family base) a u (parentTrace publish u) (runOps publish u) := by
  refine fragment_replay publish_checked h.pc h.image.loaded h.image.rights ?_ h.done.live
  refine ⟨⟨[⟨true,u.regs.get .rbx,8⟩],?_,?_⟩,⟨[],rfl,by simp⟩,trivial⟩
  · simp [observes,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,fromReg]
  · simpa only [List.forall_mem_singleton] using h.write

theorem StoreReady.after (h : StoreReady base a s u) : ReturnFrame base a s (runOps publish u) := by
  have p := h.replay
  have w := h.done
  refine ⟨h.initial,w.stack.trans h.stack,w.live, ?_,
    ⟨p.keeps_code ⟨h.image.rights.code,h.image.rights.separate⟩ h.image.loaded,h.image.rights⟩⟩
  rw [w.memory, h.out]
  exact h.kept.publish _

end Crypto.Secp256k1.Verify.X86_64
