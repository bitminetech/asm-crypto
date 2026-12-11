import Proofs.SHA512Update.ARM64FullRefill
import Proofs.SHA512Update.ARM64UnalignedTail

namespace Crypto.SHA512Update.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath LinkedReplay)
open Crypto.SHA512Blocks.ARM64 (returned)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI UpdateTailGrants updateReturned)

abbrev refillAlignedState (s : Arm64.State) (refill : Nat) :=
  returned (BufferSite.refill.enter (refillRouted (described s) refill)) 1

abbrev refillSlowStart (s : Arm64.State) (refill : Nat) :=
  runDecoded alignmentGate (refillAlignedState s refill)

private theorem destination_running {a b events} (h : LinkedReplay a events b) :
    b.status = .Running := by
  induction h with
  | nil _ live => exact live
  | step _ _ _ _ _ ih => exact ih

theorem full_refill_unaligned_returns {base : Word} {s : Arm64.State} {refill : Nat}
    (opening : Opening base s) (descriptor : DescriptorPlacement s)
    (refillPlace : FullRefillPlacement base (described s) refill)
    (unaligned : (refillAlignedState s refill).readReg64 .x20 &&& 7#64 ≠ 0#64)
    (steps : ∀ i < ((refillSlowStart s refill).readReg64 .x21).toNat / 128,
      UnalignedStepGrants base (unalignedRounds (refillSlowStart s refill) i))
    (payload : ∀ i < ((refillSlowStart s refill).readReg64 .x21).toNat / 128, ∀ j : Fin 128,
      OutsideUnaligned (refillSlowStart s refill)
        ((refillSlowStart s refill).readReg64 .x20 + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 j.val))
    (tail :
      let r := refillSlowStart s refill
      let n := (r.readReg64 .x21).toNat
      UpdateTailGrants s (runDecoded unalignedCheck (unalignedRounds r (n / 128))) (n % 128)) :
    let r := refillSlowStart s refill
    let n := (r.readReg64 .x21).toNat
    let after := unalignedRounds r (n / 128)
    let out := updateReturned (runDecoded unalignedCheck after) (n % 128)
    LinkedPath s out ∧ OrdinaryABI s out ∧ UnalignedRoundsView r after (n / 128) ∧
      (∀ i : Fin (n % 128), out.mem.read8 (after.readReg64 .x19 + 72#64 + BitVec.ofNat 64 i.val) =
        after.mem.read8 (after.readReg64 .x20 + BitVec.ofNat 64 i.val)) ∧
      (∀ p, n % 128 ≤ (p - (after.readReg64 .x19 + 72#64)).toNat → out.mem.cells p = after.mem.cells p) := by
  let q := refillAlignedState s refill
  let r := refillSlowStart s refill
  let n := (r.readReg64 .x21).toNat
  let after := unalignedRounds r (n / 128)
  have first := described_replays opening descriptor
  obtain ⟨refillPath, _, refillPC, refillLive, refillText, _⟩ := full_refill_resume refillPlace
  have routed := routeAligned refillPC refillLive refillText
  have rPC : r.pc = base + 240#64 := by
    change (runDecoded alignmentGate q).pc = _
    have pc := routed.2
    rw [if_neg unaligned] at pc
    exact pc
  have effect := alignment_effect q
  have live : r.status = .Running := effect.2.2.2.2.trans refillLive
  have text : (program base).CodeLoaded r.mem := by
    change (program base).CodeLoaded (runDecoded alignmentGate q).mem
    rw [effect.2.2.2.1]
    exact refillText
  obtain ⟨_, rounds, _, _, _⟩ :=
    unaligned_rounds_matched (n / 128) (show UnalignedPublic r r from ⟨rfl, rfl, rfl, rfl⟩)
      steps steps live live
  have afterPC : after.pc = base + 240#64 := by
    cases h : n / 128 with
    | zero => simpa only [after, h, unalignedRounds] using rPC
    | succ k =>
      have bound : k < ((refillSlowStart s refill).readReg64 .x21).toNat / 128 := by
        change k < n / 128
        rw [h]
        omega
      have atK := unaligned_step_result (steps k bound)
      simpa only [after, h, unalignedRounds] using atK.pc
  have view := unaligned_rounds_effect (n / 128) steps payload
  have short : (after.readReg64 .x21).toNat < 128 := by
    rw [show (after.readReg64 .x21).toNat = n - 128 * (n / 128) from view.remaining]
    omega
  have exit := unaligned_tail_returns afterPC (destination_running rounds) (rounds.keepsCode text)
    opening.live short tail
  exact ⟨first.path.trans (refillPath.trans (routed.1.trans ((show LinkedPath r after from ⟨_, rounds⟩).trans exit.1))),
    exit.2.1, view, exit.2.2.1, exit.2.2.2⟩

end Crypto.SHA512Update.ARM64
