import Proofs.P256Verify.X86Scan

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
open Crypto.P256.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Sign.X86_64 (storeWords store_public store_effect reduction reduction_public reduction_effect Allowed store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

attribute [local irreducible] runOps parentTrace
variable {base a b d} {s t : Cpu} {q : PointMul.Point}

theorem Scan.saveR (h : Scan base a d q 0 137 s)
    (arg : (limbs s).value = d.r) :
    Walk base a s (parentTrace (storeWords 544) s) (runOps (storeWords 544) s) 4 ∧
    Scan base a d q 1 169 (runOps (storeWords 544) s) := by
  have eff := store_effect 544 s h.live
  have reg : Saved s (runOps (storeWords 544) s) := by
    constructor <;> first | rw [eff.saved] | exact eff.live
  have replay : LinkedReplay (family base) a s (parentTrace (storeWords 544) s) (runOps (storeWords 544) s) := by
    exact fragment_replay saveR_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (store_grants 544 h.live (h.context.write_slot 544 (by decide))) reg.live
  have put := Sign.store_limbs eff.memory
  rw [arg] at put
  refine h.store (off := 544) reg (by decide) put (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [ECDH.X86_64.parent_trace_length];decide +kernel) ?_
  intro update
  refine ⟨update.point 0 (by decide) (by decide) h.progress.peer,?_,?_,?_⟩
  · exact fun _ => put.value
  · intro lt;omega
  · intro lt;omega

theorem Scan.saveS (h : Scan base a d q 1 248 s)
    (arg : (limbs s).value = d.z) :
    Walk base a s (parentTrace (storeWords 576) s) (runOps (storeWords 576) s) 4 ∧
    Scan base a d q 2 280 (runOps (storeWords 576) s) := by
  have eff := store_effect 576 s h.live
  have reg : Saved s (runOps (storeWords 576) s) := by
    constructor <;> first | rw [eff.saved] | exact eff.live
  have replay : LinkedReplay (family base) a s (parentTrace (storeWords 576) s) (runOps (storeWords 576) s) := by
    exact fragment_replay saveS_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (store_grants 576 h.live (h.context.write_slot 576 (by decide))) reg.live
  have put := Sign.store_limbs eff.memory
  rw [arg] at put
  refine h.store (off := 576) reg (by decide) put (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [ECDH.X86_64.parent_trace_length];decide +kernel) ?_
  intro update
  refine ⟨update.point 0 (by decide) (by decide) h.progress.peer,?_,?_,?_⟩
  · intro _;rw [update.word 544 (by decide) (by decide),h.progress.first (by decide)]
  · exact fun _ => put.value
  · intro lt;omega

theorem Scan.reduceE (h : Scan base a d q 2 308 s)
    (arg : (limbs s).value = d.e) :
    Walk base a s (parentTrace reduction s) (runOps reduction s) 12 ∧
    Scan base a d q 2 351 (runOps reduction s) ∧
    (limbs (runOps reduction s)).value = d.e % order := by
  have eff := reduction_effect s h.live h.context.order_words
  have reg : Saved s (runOps reduction s) := ⟨eff.regs .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    eff.regs .r13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    eff.regs .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    eff.regs .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    eff.regs .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    eff.regs .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),eff.live⟩
  have replay : LinkedReplay (family base) a s (parentTrace reduction s) (runOps reduction s) := by
    exact fragment_replay reduceE_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (reduction_grants h.live h.context.read_pool) reg.live
  have step := h.advance reg eff.memory (next := 351)
    (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [ECDH.X86_64.parent_trace_length])
  exact ⟨step.1,step.2,by rw [eff.words,Sign.reduceOrder_value,show PublicKey.order = order from rfl,arg]⟩

theorem Scan.saveE (h : Scan base a d q 2 351 s)
    (arg : (limbs s).value = d.e % order) :
    Walk base a s (parentTrace (storeWords 608) s) (runOps (storeWords 608) s) 4 ∧
    Scan base a d q 3 383 (runOps (storeWords 608) s) := by
  have eff := store_effect 608 s h.live
  have reg : Saved s (runOps (storeWords 608) s) := by
    constructor <;> first | rw [eff.saved] | exact eff.live
  have replay : LinkedReplay (family base) a s (parentTrace (storeWords 608) s) (runOps (storeWords 608) s) := by
    exact fragment_replay saveE_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (store_grants 608 h.live (h.context.write_slot 608 (by decide))) reg.live
  have put := Sign.store_limbs eff.memory
  rw [arg] at put
  refine h.store (off := 608) reg (by decide) put (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [ECDH.X86_64.parent_trace_length];decide +kernel) ?_
  intro update
  refine ⟨update.point 0 (by decide) (by decide) h.progress.peer,?_,?_,?_⟩
  · intro _;rw [update.word 544 (by decide) (by decide),h.progress.first (by decide)]
  · intro _;rw [update.word 576 (by decide) (by decide),h.progress.second (by decide)]
  · exact fun _ => put.value

end Crypto.P256.Verify.X86_64
