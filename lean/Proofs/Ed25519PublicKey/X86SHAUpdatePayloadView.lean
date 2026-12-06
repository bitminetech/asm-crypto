import Proofs.Ed25519PublicKey.X86SHAUpdateCount

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state)

private theorem countByteGap (base : Val) (i : Fin 8) :
    32 ≤ (base + 64#64 + BitVec.ofNat 64 i.val - (base + 72#64)).toNat := by
  have distance : base + 64#64 + BitVec.ofNat 64 i.val - (base + 72#64) =
      64#64 + BitVec.ofNat 64 i.val - 72#64 := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      _ = (64#64 + BitVec.ofNat 64 i.val) + base := by ac_rfl
      _ = ((64#64 + BitVec.ofNat 64 i.val - 72#64) + 72#64) + base := by rw [BitVec.sub_add_cancel]
      _ = _ := by ac_rfl
  rw [distance]
  exact (show ∀ j : Fin 8, 32 ≤ (64#64 + BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) i

structure SeedUpdatedPayload (s : Cpu) : Prop where
  count : (updateReturned s).mem.readSize .q (s.regs.get .rdi + 64#64) = 32#64
  bytes : ∀ i : Fin 32, (updateReturned s).mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 i.val) =
    (updateSaved s).mem.read (s.regs.get .rsi + updateOffsetWord (updateSaved s) + BitVec.ofNat 64 i.val)

set_option maxRecDepth 8192 in
theorem seedUpdate_payloadView {base auth s link} (data : SeedUpdateData s) (front : SHAUpdateCopyFront base auth s)
    (restored : SeedUpdateReturnedView s link)
    (source : ∀ i : Fin 32, 8 ≤
      (s.regs.get .rsi + updateOffsetWord (updateSaved s) + BitVec.ofNat 64 i.val - (s.regs.get .rdi + 64#64)).toNat) :
    SeedUpdatedPayload s := by
  let start := updateCopyStart s
  let copied := updateCopied s
  have plan := seedUpdate_control s data
  have savedLive : (updateSaved s).ms = none := by
    rw [show updateSaved s = _ from caller_enter_execution s 8#64 4 data.live,
      (entered_caller_state s 8#64 4).1]
    exact data.live
  have actual := seedCopyDone_bytes start plan.copyInput
  have late := seedCopyPrefix_effect start plan.copyInput 32 (by decide)
  have last := copyTest_effect (seedCopyPrefix start 32) late.live
    (by rw [late.pc]; exact plan.copyInput.exit)
  refine ⟨?_, ?_⟩
  · rw [restored.memory]
    have kept : copied.mem.readSize .q (s.regs.get .rdi + 64#64) =
        (updateDescriptor s).mem.readSize .q (s.regs.get .rdi + 64#64) := by
      apply Mem.readN_congr
      intro j fit
      let p := s.regs.get .rdi + 64#64 + BitVec.ofNat 64 j
      have away : 32 ≤ (p - start.regs.get .rdi).toNat := by
        rw [show start.regs.get .rdi = _ from plan.copyDest]
        exact countByteGap (s.regs.get .rdi) ⟨j, fit⟩
      exact (congrArg (fun m : Mem => m.read p) last.memory).trans
        ((late.preserved p away).trans (updateCopyStart_fromDescriptor front p))
    rw [kept, ← plan.state]
    exact updateDescriptor_newCount (updateSaved s) savedLive data.count data.length
  · intro i
    let p := s.regs.get .rsi + updateOffsetWord (updateSaved s) + BitVec.ofNat 64 i.val
    have copy : copied.mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 i.val) = start.mem.read p := by
      change _ = start.mem.read (s.regs.get .rsi + updateOffsetWord (updateSaved s) + BitVec.ofNat 64 i.val)
      rw [← plan.copyDest, ← plan.copySource]
      exact actual.2 i
    rw [restored.memory, copy, updateCopyStart_fromDescriptor front p,
      show (updateDescriptor s).mem = _ from updateDescriptor_memory (updateSaved s) savedLive, plan.state]
    exact store64_outside _ _ _ p (source i)

end Crypto.Ed25519.PublicKey.X86_64
