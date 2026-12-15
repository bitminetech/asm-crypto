import Proofs.KzgBatchInverse.RISCVBody

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)

variable {c d : Context} {s t : CPU}

open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index)
open Crypto.Poly1305.RISCV64 (frameSlotAddress savedOffset)
open Crypto.X25519.Invert.RISCV64 (dataGrants_append)

structure Link (c : Context) : Prop where
  aligned : c.entry.reg 1#5 &&& ~~~(1#64) = c.entry.reg 1#5

theorem Answer.returned (a : Answer c s) (k : Link c) :
    Restored c.entry (zeroed s) (exitState s) :=
  exit_effect a.regs.active.saved a.regs.layout.good a.regs.stack k.aligned

theorem Answer.reads (a : Answer c s) :
    ∀ slot ∈ frameSlots, (Access.read (frameSlotAddress 64 (zeroed s) slot) .double).permitted
      (zeroed s).mem = true := by
  have b := a.regs.ready
  have stack : (zeroed s).reg 2#5 = c.frame.low := by
    rw [zero_effect,Crypto.RISCV64.reg_put];exact a.regs.stack
  have mem : (zeroed s).mem = s.mem := by rw [zero_effect];rfl
  intro slot h
  rw [show frameSlots = (List.range 13).map frameSlot by decide +kernel] at h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  let j : Fin 13 := ⟨i,List.mem_range.mp hi⟩
  change (Access.read (frameSlotAddress 64 (zeroed s) (frameSlot j.val)) .double).permitted _ = true
  rw [frameSlotAddress,savedOffset,frameSlot_index j]
  have address : (zeroed s).reg 2#5 + BitVec.ofNat 64 (64 + 8 * j.val) =
      (c.entry.reg 2#5 - 112#64) + BitVec.ofNat 64 (8 * j.val) := by
    rw [stack,BitVec.ofNat_add]
    change c.entry.reg 2#5 - 176#64 + _ = _
    bv_omega
  rw [address,mem]
  have rd := caller_region_read _ _ (save_valid b.layout.good)
    (fun p hit => b.read p (.inr (.inr (b.saveArea p hit)))) (8*j.val) 8 (by change 8*j.val+8 ≤ 112;omega)
  rw [b.layout.good.saved_eq] at rd
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,rd⟩
  have eq := b.layout.stack
  change (c.entry.reg 2#5 - 176#64).toNat % 16 = 0 at eq
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at eq ⊢
  omega

theorem Answer.leave (a : Answer c s) : c.Path s (observations restore s) (exitState s) := by
  refine embed_main (fragment_replay (fragments c.entry).restoreOK a.regs.pc
    a.regs.ready.main a.regs.ready.exec ?_)
  rw [restore_split,dataGrants_append]
  exact ⟨by rw [success_bytes];exact ⟨rfl,trivial⟩,restore_grants _ a.reads⟩

theorem exit_public (same : Public c d) (a : Answer c s) (b : Answer d t) :
    observations restore s = observations restore t ∧ (observations restore s).length ≤ 16 := by
  have pc : s.pc = t.pc := by rw [a.regs.pc,b.regs.pc,same.base]
  have sp : s.reg 2#5 = t.reg 2#5 := by rw [a.regs.stack,b.regs.stack,same.stack]
  exact ⟨restore_public pc sp,by change 16 ≤ 16;decide⟩

end Crypto.Kzg.BatchInverse.RISCV64
