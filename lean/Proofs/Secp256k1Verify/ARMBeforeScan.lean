import Proofs.Secp256k1Verify.ARMRoute

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Sign.ARM64 (storeWords store_public store_effect reduction reduction_public reduction_effect)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open ECDH.ARM64 (Reads)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

structure BeforeScan (base : BitVec 64) (d : Request) (q : PointMul.Point) (s : State) : Prop
    extends Station base d s where
  pc : s.pc = base + 68#64
  peer : Coordinates s.mem (s.sp + 0#64) q

variable {base d} {s t : State} {q : PointMul.Point}
attribute [local irreducible] runDecoded decodedEvents

theorem BeforeScan.start (h : BeforeScan base d q s) :
    Walk base s (decodedEvents resetFlag s) (runDecoded resetFlag s) 1 ∧
    Scan base d q 0 72 (runDecoded resetFlag s) := by
  obtain ⟨pc,mem,stack,digest,sig,out,pool,flag,plat,live⟩ := reset_effect s h.live
  have replay : LinkedExecution (program base) s (decodedEvents resetFlag s) (runDecoded resetFlag s) := by
    obtain ⟨_,path⟩ := fragment_replay resetFlag_checked h.pc h.context.point.code live
    rw [← path.decoded_events]
    exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted resetFlag_checked)
  have k : Stable s.mem (runDecoded resetFlag s).mem (s.sp) 928 := by
    rw [mem]
    exact Stable.refl _ _ _
  refine ⟨⟨replay,stack,out,plat,k,(by rw [Crypto.HMACSHA256.ARM64.decodedEvents_length];decide +kernel)⟩,⟨?_,?_,digest.trans h.digest,sig.trans h.signature,pool.trans h.pool,live⟩,
    ?_,flag,⟨?_,by intro lt;omega,by intro lt;omega,by intro lt;omega⟩⟩
  · rw [stack,pool]
    exact h.context.transfer k (by rw [mem];exact h.context.point.mul.window)
  · rw [mem,stack]
    exact h.grants
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · rw [stack,mem]
    exact h.peer

theorem BeforeScan.paired (h : BeforeScan base d q s) (g : BeforeScan base d q t)
    (stack : s.sp = t.sp) :
    ∃ u v ev, Walk base s ev u 401 ∧ Walk base t ev v 401 ∧
      Routed base d q u ∧ Routed base d q v := by
  obtain ⟨p,c⟩ := h.start
  obtain ⟨l,b'⟩ := g.start
  obtain ⟨u,v,ev,r₁,r₂,f₁,f₂⟩ := c.paired b' (p.stack.trans (stack.trans l.stack.symm))
  refine ⟨u,v,_,p.join r₁,?_,f₁,f₂⟩
  rw [resetFlag_public (h.pc.trans g.pc.symm) stack]
  exact l.join r₂

end Crypto.Secp256k1.Verify.ARM64
