import Proofs.P256Verify.X86DecodeStart

namespace Crypto.P256.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)

open Crypto.P256.PointLoad.X86_64 (clipped inputAt outputAt)

structure Decoded (base : BitVec 64) (a : Authority) (s : Cpu) (events : List Crypto.X86_64.Event) (t : Cpu) : Prop where
  start : DecodeStart base a s
  run : LinkedReplay (PointLoad.X86_64.family (liftBase base)) a (liftStart s) events t
  finish : ECDH.X86_64.LoadedPeer (liftBase base) (liftStart s) t
  cost : events.length ≤ 2100

attribute [local irreducible] liftStart entrance initialKey
variable {base a s t}

theorem DecodeStart.paired {b} (h : DecodeStart base a s) (g : DecodeStart base b t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (input : s.regs.get .rdi = t.regs.get .rdi)
    (key : initialKey s = initialKey t) :
    ∃ u v tr, Decoded base a s tr u ∧ Decoded base b t tr v := by
  obtain ⟨l,hl,ea⟩ := h.child
  obtain ⟨r,hr,eb⟩ := g.child
  have sp : localSP s = localSP t := by rw [localSP,localSP,stack]
  have pub : PointLoad.X86_64.SamePublic (clipped l) (clipped r) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · change (inputAt l.cpu).base = (inputAt r.cpu).base
      rw [hl,hr,h.input,g.input];exact input
    · change (outputAt l.cpu).base = (outputAt r.cpu).base
      rw [hl,hr,h.output,g.output,sp]
    · change l.cpu.regs.get .rsp = r.cpu.regs.get .rsp
      rw [hl,hr,h.sp,g.sp,sp]
    · change l.cpu.mem.readSize .q (l.cpu.regs.get .rsp) = r.cpu.mem.readSize .q (r.cpu.regs.get .rsp)
      rw [hl,hr]
      exact h.called.link.trans g.called.link.symm
    · change ECDH.X86_64.initialKey l.cpu = ECDH.X86_64.initialKey r.cpu
      rw [hl,hr]
      exact h.key.trans (key.trans g.key.symm)
  obtain ⟨ev,u,v,p,q,lu,rv,bound⟩ := PointLoad.X86_64.paired pub
  obtain ⟨px,fx⟩ := Loader.restore_peer l p lu
  obtain ⟨py,fy⟩ := Loader.restore_peer r q rv
  rw [hl] at px fx
  rw [hr] at py fy
  rw [ea] at px
  rw [eb] at py
  exact ⟨_,_,ev,⟨h,px,fx,bound⟩,⟨g,py,fy,bound⟩⟩

end Crypto.P256.Verify.X86_64
