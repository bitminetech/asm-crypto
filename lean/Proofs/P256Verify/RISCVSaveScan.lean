import Proofs.P256Verify.RISCVScan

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
open Crypto.P256.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Sign.RISCV64 (scalarWords wordsAt)
open Sign.RISCV64 (storeWords store_public store_effect reduction reduction_public reduction_effect Readable store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

attribute [local irreducible] runOps observations
variable {base d} {s t : CPU} {q : PointMul.Point}

theorem Scan.saveR (h : Scan base d q 0 470 s)
    (arg : (scalarWords s).value = d.r) :
    Walk base s (observations (storeWords 544 4 4) s) (runOps (storeWords 544 4 4) s) 4 ∧
    Scan base d q 1 486 (runOps (storeWords 544 4 4) s) := by
  have eff := store_effect 544 4 4 s
  have reg : Saved s (runOps (storeWords 544 4 4) s) := by
    constructor <;> unfold CPU.reg <;> rw [eff.saved]
  have replay : Replay (program base) s (observations (storeWords 544 4 4) s) (runOps (storeWords 544 4 4) s) := by
    exact fragment_replay (saveR_checked base) h.pc h.context.point.code h.context.point.exec
      (store_grants 544 4 4 (h.context.write_slot 544 (by decide) (by decide)))
  have put := Sign.store_limbs eff.memory
  rw [arg] at put
  refine h.store (off := 544) reg (by decide) put (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [PointMul.RISCV64.observations_length];decide +kernel) ?_
  intro update
  refine ⟨update.point 0 (by decide) (by decide) h.progress.peer,?_,?_,?_⟩
  · exact fun _ => put.value
  · intro lt;omega
  · intro lt;omega

theorem Scan.saveS (h : Scan base d q 1 870 s)
    (arg : (scalarWords s).value = d.z) :
    Walk base s (observations (storeWords 576 4 4) s) (runOps (storeWords 576 4 4) s) 4 ∧
    Scan base d q 2 886 (runOps (storeWords 576 4 4) s) := by
  have eff := store_effect 576 4 4 s
  have reg : Saved s (runOps (storeWords 576 4 4) s) := by
    constructor <;> unfold CPU.reg <;> rw [eff.saved]
  have replay : Replay (program base) s (observations (storeWords 576 4 4) s) (runOps (storeWords 576 4 4) s) := by
    exact fragment_replay (saveS_checked base) h.pc h.context.point.code h.context.point.exec
      (store_grants 576 4 4 (h.context.write_slot 576 (by decide) (by decide)))
  have put := Sign.store_limbs eff.memory
  rw [arg] at put
  refine h.store (off := 576) reg (by decide) put (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [PointMul.RISCV64.observations_length];decide +kernel) ?_
  intro update
  refine ⟨update.point 0 (by decide) (by decide) h.progress.peer,?_,?_,?_⟩
  · intro _;rw [update.word 544 (by decide) (by decide),h.progress.first (by decide)]
  · exact fun _ => put.value
  · intro lt;omega

theorem Scan.reduceE (h : Scan base d q 2 1182 s)
    (arg : (scalarWords s).value = d.e) :
    Walk base s (observations reduction s) (runOps reduction s) 34 ∧
    Scan base d q 2 1316 (runOps reduction s) ∧
    (scalarWords (runOps reduction s)).value = d.e % order := by
  obtain ⟨words,eff⟩ := reduction_effect s h.context.order_words
  have reg : Saved s (runOps reduction s) := ⟨eff.stack,eff.r18,eff.r19,eff.r20,eff.r25,eff.r21⟩
  have replay : Replay (program base) s (observations reduction s) (runOps reduction s) := by
    exact fragment_replay (reduceE_checked base) h.pc h.context.point.code h.context.point.exec
      (reduction_grants h.context.read_pool)
  have step := h.advance reg eff.memory (next := 1316)
    (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [PointMul.RISCV64.observations_length])
  exact ⟨step.1,step.2,by rw [words,Sign.reduceOrder_value,show PublicKey.order = order from rfl,arg]⟩

theorem Scan.saveE (h : Scan base d q 2 1316 s)
    (arg : (scalarWords s).value = d.e % order) :
    Walk base s (observations (storeWords 608 4 4) s) (runOps (storeWords 608 4 4) s) 4 ∧
    Scan base d q 3 1332 (runOps (storeWords 608 4 4) s) := by
  have eff := store_effect 608 4 4 s
  have reg : Saved s (runOps (storeWords 608 4 4) s) := by
    constructor <;> unfold CPU.reg <;> rw [eff.saved]
  have replay : Replay (program base) s (observations (storeWords 608 4 4) s) (runOps (storeWords 608 4 4) s) := by
    exact fragment_replay (saveE_checked base) h.pc h.context.point.code h.context.point.exec
      (store_grants 608 4 4 (h.context.write_slot 608 (by decide) (by decide)))
  have put := Sign.store_limbs eff.memory
  rw [arg] at put
  refine h.store (off := 608) reg (by decide) put (by rw [eff.pc,h.pc,BitVec.add_assoc];rfl) replay (by rw [PointMul.RISCV64.observations_length];decide +kernel) ?_
  intro update
  refine ⟨update.point 0 (by decide) (by decide) h.progress.peer,?_,?_,?_⟩
  · intro _;rw [update.word 544 (by decide) (by decide),h.progress.first (by decide)]
  · intro _;rw [update.word 576 (by decide) (by decide),h.progress.second (by decide)]
  · exact fun _ => put.value

end Crypto.P256.Verify.RISCV64
