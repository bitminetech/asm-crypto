import Proofs.P256Verify.RISCVDecodeStart

namespace Crypto.P256.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)

open Crypto.P256.PointLoad.RISCV64 (clipped inputAt outputAt)

structure Decoded (base : BitVec 64) (s : CPU) (events : List (List Crypto.RISCV64.Access)) (t : CPU) : Prop where
  start : DecodeStart base s
  run : Replay (LoadCode.imagesAt (liftBase base)) (liftStart s) events t
  finish : ECDH.RISCV64.LoadedPeer (liftBase base) (liftStart s) t
  cost : events.length ≤ 2800

attribute [local irreducible] liftStart entrance initialKey
variable {base s t}

theorem DecodeStart.paired (h : DecodeStart base s) (g : DecodeStart base t)
    (stack : s.reg 2 = t.reg 2) (input : s.reg 10 = t.reg 10)
    (key : initialKey s = initialKey t) :
    ∃ u v tr, Decoded base s tr u ∧ Decoded base t tr v := by
  obtain ⟨l,hl⟩ := h.child
  obtain ⟨r,hr⟩ := g.child
  have sp : localSP s = localSP t := by rw [localSP,localSP,stack]
  have pub : PointLoad.RISCV64.SamePublic (clipped l) (clipped r) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · change (inputAt l.cpu).base = (inputAt r.cpu).base
      rw [hl,hr,h.input,g.input];exact input
    · change (outputAt l.cpu).base = (outputAt r.cpu).base
      rw [hl,hr,h.output,g.output,sp]
    · change l.cpu.reg 2 = r.cpu.reg 2
      rw [hl,hr,h.sp,g.sp,sp]
    · change l.cpu.reg 1 = r.cpu.reg 1
      rw [hl,hr]
      exact h.called.link.trans g.called.link.symm
    · change ECDH.RISCV64.initialKey (clipped l).cpu = ECDH.RISCV64.initialKey (clipped r).cpu
      rw [ECDH.RISCV64.clipped_key,ECDH.RISCV64.clipped_key,hl,hr]
      exact h.key.trans (key.trans g.key.symm)
  obtain ⟨ev,u,v,p,q,lu,rv,bound⟩ := PointLoad.RISCV64.paired pub
  obtain ⟨left,px,fx⟩ := Loader.restore_peer l p lu
  obtain ⟨right,py,fy⟩ := Loader.restore_peer r q rv
  rw [hl] at px fx
  rw [hr] at py fy
  exact ⟨_,_,ev,⟨h,px,fx,bound⟩,⟨g,py,fy,bound⟩⟩

end Crypto.P256.Verify.RISCV64
