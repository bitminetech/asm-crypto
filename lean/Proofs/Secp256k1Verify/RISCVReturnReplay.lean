import Proofs.Secp256k1Verify.RISCVPublish

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)

theorem opening_replay {base s} (c : Initial base s)
    (image : Loaded (program base) s.mem)
    (exec : CodeGrants VerifyImage.RISCV64.instructions base s) (align : (frame s).base.toNat % 8 = 0) :
    Replay (program base) s (observations saveCode s) (framed s) := by
  exact fragment_replay (opening_checked base) (by rw [c.pc]; exact (BitVec.add_zero base).symm) image exec (save_grants s align c.frameWrite)

structure ReturnFrame (base : BitVec 64) (s u : CPU) : Prop where
  initial : Initial base s
  stack : u.reg 2 = s.reg 2 - 944#64
  kept : Spills (framed s).mem u.mem (s.reg 2 - 112#64) (s.reg 13) 104
  image : Loaded (program base) u.mem
  exec : CodeGrants VerifyImage.RISCV64.instructions base u
  aligned : (frame s).base.toNat % 8 = 0

structure StoreReady (base : BitVec 64) (s u : CPU) : Prop extends ReturnFrame base s u where
  pc : u.pc = base + 1806#64
  out : u.reg 20 = s.reg 13
  write : (Access.write (u.reg 20) .double).permitted u.mem = true

variable {base s u}

attribute [local irreducible] runOps observations

theorem ReturnFrame.restored (h : ReturnFrame base s u) : Restored s u (runOps restoreCode u) :=
  restore_result h.initial h.stack h.kept

theorem ReturnFrame.replay (h : ReturnFrame base s u) (pc : u.pc = base + 1812#64) :
    Replay (program base) u (observations restoreCode u) (runOps restoreCode u) := by
  exact fragment_replay (closing_checked base) pc h.image h.exec (closing_grants h.initial h.stack h.aligned h.kept)

theorem StoreReady.done (_h : StoreReady base s u) : Written u (runOps publish u) :=
  publish_effect (s := u)

theorem StoreReady.replay (h : StoreReady base s u) :
    Replay (program base) u (observations publish u) (runOps publish u) := by
  refine fragment_replay (publish_checked base) h.pc h.image h.exec ?_
  refine ⟨?_,rfl,trivial⟩
  change ((Access.write (u.reg 20 + 0#64) .double).permitted u.mem && true) = true
  rw [BitVec.add_zero,h.write]; rfl

theorem StoreReady.after (h : StoreReady base s u) : ReturnFrame base s (runOps publish u) := by
  have p := h.replay
  have w := h.done
  refine ⟨h.initial,w.stack.trans h.stack, ?_,
    p.keeps_code h.image, p.keeps_exec (r := ()) h.exec, h.aligned⟩
  rw [w.memory, h.out]
  exact h.kept.publish _

end Crypto.Secp256k1.Verify.RISCV64
