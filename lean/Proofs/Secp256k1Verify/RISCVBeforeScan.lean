import Proofs.Secp256k1Verify.RISCVRoute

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
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Sign.RISCV64 (scalarWords wordsAt)
open Sign.RISCV64 (storeWords store_public store_effect reduction reduction_public reduction_effect Readable store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

structure BeforeScan (base : BitVec 64) (d : Request) (q : PointMul.Point) (s : CPU) : Prop
    extends Station base d s where
  pc : s.pc = base + 84#64
  peer : Coordinates s.mem (s.reg 2 + 0#64) q

variable {base d} {s t : CPU} {q : PointMul.Point}
attribute [local irreducible] runOps observations

theorem BeforeScan.start (h : BeforeScan base d q s) :
    Walk base s (observations resetFlag s) (runOps resetFlag s) 1 ∧
    Scan base d q 0 86 (runOps resetFlag s) := by
  obtain ⟨pc,mem,stack,digest,sig,out,pool,flag⟩ := reset_effect s
  have replay : Replay (program base) s (observations resetFlag s) (runOps resetFlag s) := by
    exact fragment_replay (resetFlag_checked base) h.pc h.context.point.code h.context.point.exec
      (show DataGrants resetFlag s from ⟨rfl,trivial⟩)
  have k : Stable s.mem (runOps resetFlag s).mem (s.reg 2) 992 := by
    rw [mem]
    exact Stable.refl _ _ _
  refine ⟨⟨replay,stack,out,k,(by rw [PointMul.RISCV64.observations_length];decide +kernel)⟩,⟨?_,?_,digest.trans h.digest,sig.trans h.signature,pool.trans h.pool⟩,
    ?_,flag,⟨?_,by intro lt;omega,by intro lt;omega,by intro lt;omega⟩⟩
  · rw [stack,pool]
    exact h.context.transfer k (by rw [mem];exact h.context.point.mul.window)
  · rw [mem,stack]
    exact h.grants
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · rw [stack,mem]
    exact h.peer

theorem BeforeScan.paired (h : BeforeScan base d q s) (g : BeforeScan base d q t)
    (stack : s.reg 2 = t.reg 2) :
    ∃ u v ev, Walk base s ev u 401 ∧ Walk base t ev v 401 ∧
      Routed base d q u ∧ Routed base d q v := by
  obtain ⟨p,c⟩ := h.start
  obtain ⟨l,b'⟩ := g.start
  obtain ⟨u,v,ev,r₁,r₂,f₁,f₂⟩ := c.paired b' (p.stack.trans (stack.trans l.stack.symm))
  refine ⟨u,v,_,p.join r₁,?_,f₁,f₂⟩
  rw [resetFlag_public (h.pc.trans g.pc.symm)]
  exact l.join r₂

end Crypto.Secp256k1.Verify.RISCV64
