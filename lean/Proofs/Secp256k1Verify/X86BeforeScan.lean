import Proofs.Secp256k1Verify.X86Route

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
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Sign.X86_64 (storeWords store_public store_effect reduction reduction_public reduction_effect Allowed store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

structure BeforeScan (base : BitVec 64) (a : Authority) (d : Request) (q : PointMul.Point) (s : Cpu) : Prop
    extends Station base a d s where
  pc : s.rip = base + 57#64
  peer : Coordinates (byteView s.mem) (s.regs.get .rsp + 0#64) q

variable {base a b d} {s t : Cpu} {q : PointMul.Point}
attribute [local irreducible] runOps parentTrace

theorem BeforeScan.start (h : BeforeScan base a d q s) :
    Walk base a s (parentTrace resetFlag s) (runOps resetFlag s) 1 ∧
    Scan base a d q 0 59 (runOps resetFlag s) := by
  obtain ⟨pc,mem,stack,digest,sig,out,pool,flag,live⟩ := reset_effect s h.live
  have replay : LinkedReplay (family base) a s (parentTrace resetFlag s) (runOps resetFlag s) := by
    exact fragment_replay resetFlag_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (show DataGrants a resetFlag s from ⟨⟨[],rfl,by simp⟩,trivial⟩) live
  have k : Stable (byteView s.mem) (byteView (runOps resetFlag s).mem) (s.regs.get .rsp) 920 := by
    rw [mem]
    exact Stable.refl _ _ _
  refine ⟨⟨replay,stack,out,k,(by rw [ECDH.X86_64.parent_trace_length];decide +kernel)⟩,⟨?_,?_,digest.trans h.digest,sig.trans h.signature,pool.trans h.pool,live⟩,
    ?_,flag,⟨?_,by intro lt;omega,by intro lt;omega,by intro lt;omega⟩⟩
  · rw [stack,pool]
    exact h.context.transfer k
  · rw [mem,stack]
    exact h.grants
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · rw [stack,mem]
    exact h.peer

theorem BeforeScan.paired (h : BeforeScan base a d q s) (g : BeforeScan base b d q t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u v ev, Walk base a s ev u 401 ∧ Walk base b t ev v 401 ∧
      Routed base a d q u ∧ Routed base b d q v := by
  obtain ⟨p,c⟩ := h.start
  obtain ⟨l,b'⟩ := g.start
  obtain ⟨u,v,ev,r₁,r₂,f₁,f₂⟩ := c.paired b' (p.stack.trans (stack.trans l.stack.symm))
  refine ⟨u,v,_,p.join r₁,?_,f₁,f₂⟩
  rw [resetFlag_public (h.pc.trans g.pc.symm) h.live g.live]
  exact l.join r₂

end Crypto.Secp256k1.Verify.X86_64
