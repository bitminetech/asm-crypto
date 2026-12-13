import Proofs.Ed25519Verify.RISCV64PowerParcels
import Proofs.Ed25519PointDecode.RISCV64DecoderTrace

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)
open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.PointDecode.RISCV64

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

inductive DecoderParcel (base p : Addr) : Prop where
  | wrapper : ParcelStart instructions base p → DecoderParcel base p
  | add : ParcelStart Crypto.Ed25519.Add.RISCV64.instructions (base + BitVec.ofNat 64 addOffset) p →
      DecoderParcel base p
  | sub : ParcelStart Crypto.Ed25519.Sub.RISCV64.instructions (base + BitVec.ofNat 64 subOffset) p →
      DecoderParcel base p
  | freeze : ParcelStart Crypto.Ed25519.Freeze.riscvInstructions (base + BitVec.ofNat 64 freezeOffset) p →
      DecoderParcel base p
  | mul : ParcelStart Crypto.Ed25519.FeMul.RISCV64.instructions (base + BitVec.ofNat 64 mulOffset) p →
      DecoderParcel base p
  | power : ParcelStart Crypto.Ed25519.FePow.RISCV64.instructions (base + BitVec.ofNat 64 powOffset) p →
      DecoderParcel base p

private theorem field_sites {base op s ev} (h : FieldTrace base op s ev) :
    FetchSites (DecoderParcel base) ev := by
  cases h with
  | mul path => exact FetchSites.map (replay_parcels path) (fun _ => .mul)
  | add path => exact FetchSites.map (replay_parcels path.full) (fun _ => .add)
  | sub path => exact FetchSites.map (replay_parcels path.full) (fun _ => .sub)
  | freeze path => exact FetchSites.map (replay_parcels path.full) (fun _ => .freeze)
  | pow call =>
    refine (power_sites call.clipped).map (fun _ hit => hit.elim DecoderParcel.power (fun hm => .mul ?_))
    rw [BitVec.add_assoc] at hm
    exact hm

private theorem stage_shape : ∀ i : Fin candidateStages.size,
    inSequence (stageCode i) ((instructions.drop (stageAt i).first).take (stageCode i).length) := by
  unfold inSequence
  decide +kernel

private theorem stage_sites {base i s ev} (h : StageTrace base i s ev) :
    FetchSites (DecoderParcel base) ev := by
  obtain ⟨tail, child, rfl⟩ := h.child
  have here : s.pc = base + BitVec.ofNat 64 (byteLength (instructions.take (stageAt i).first)) := by
    rw [show byteLength (instructions.take (stageAt i).first) = (stageAt i).startPC from (candidateStages_decoded i).1]
    exact h.entry
  exact (FetchSites.map (window_parcels (stageAt i).first here (stage_shape i))
    (fun _ => DecoderParcel.wrapper)).append (field_sites child)

private theorem part_sites {base root p ev} (h : PublicPart base root p ev) :
    FetchSites (DecoderParcel base) ev := by
  cases h with
  | @control f _ pc _ _ _ => exact FetchSites.map (control_parcels f pc) (fun _ => .wrapper)
  | field run _ _ _ _ => exact stage_sites run

private theorem public_sites {base root parts ev} (h : PublicTrace base root parts ev) :
    FetchSites (DecoderParcel base) ev := by
  induction h with
  | nil => simp [FetchSites]
  | cons one _ ih => exact (part_sites one).append ih

private theorem prefix_sites {base root n ev} (h : PrefixTrace base root n ev) :
    FetchSites (DecoderParcel base) ev := by
  induction h with
  | nil => simp [FetchSites]
  | next _ _ _ stage _ ih => exact ih.append (stage_sites stage)

private theorem candidate_sites {base root ev} (h : CandidateTrace base root ev) :
    FetchSites (DecoderParcel base) ev := by
  obtain ⟨_, _, rfl, setup, fields⟩ := h
  exact (public_sites setup).append (prefix_sites fields)

theorem decoder_sites {base root ev} (h : DecoderObservations base root ev) :
    FetchSites (DecoderParcel base) ev := by
  unfold DecoderObservations at h
  split at h
  · exact public_sites h
  · obtain ⟨_, _, rfl, left, right⟩ := h
    exact (candidate_sites left).append (public_sites right)

end Crypto.Ed25519.Verify.RISCV64
