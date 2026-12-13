import Proofs.Ed25519Verify.RISCV64DecoderPlatform
import Proofs.Ed25519PointDecode.RISCV64ChildTrace

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp decodeNative nativeInstruction CallerText observePolyCode)
open Crypto.Ed25519.Hash.RISCV64 (PlatformRegister)
open Crypto.Poly1305.RISCV64 (Replay Op decodeAt decoded fetch)
open Crypto.Keccak256 (byteLength DecodedBytes decodedBytes instructionAt)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def ParcelStart (image : List (Array UInt8)) (base p : Addr) : Prop :=
  ∃ (left : List (Array UInt8)) (parcel : Array UInt8) (right : List (Array UInt8)),
    image = left ++ parcel :: right ∧ p = base + BitVec.ofNat 64 (byteLength left)

theorem fetch_parcel {image : List (Array UInt8)} {base : Addr} {s : CPU} {op : Op}
    (fetched : fetch image base s = some op) : ParcelStart image base s.pc := by
  unfold fetch at fetched
  obtain ⟨pickedOp, atPC, _⟩ := Option.bind_eq_some_iff.mp fetched
  unfold decodeAt instructionAt at atPC
  obtain ⟨sites, scanned, selected⟩ := Option.bind_eq_some_iff.mp atPC
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp selected
  have one : entry = ((s.pc - base).toNat, pickedOp) :=
    Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have hit := List.mem_of_find?_eq_some picked
  rw [one] at hit
  unfold decoded at scanned
  obtain ⟨site⟩ := decodedBytes scanned hit
  refine ⟨site.before, site.bytes, site.after, site.partition, ?_⟩
  have pos : (s.pc - base).toNat = byteLength site.before := by simpa using site.address
  rw [← pos, BitVec.ofNat_toNat]
  bv_omega

theorem replay_parcels {image : List (Array UInt8)} {base : Addr} {s out : CPU}
    {code : List Op} {ev : List (List Access)} (run : Replay image base s code ev out) :
    ∀ e ∈ ev, ∀ p w, e.head? = some (.fetch p w) → ParcelStart image base p := by
  induction run with
  | nil => simp
  | @step s out op code ev decoded _ tail ih =>
    intro e seen p w head
    rcases List.mem_cons.mp seen with rfl | later
    · rw [polyAccessHead] at head
      cases head
      exact fetch_parcel decoded
    · exact ih e later p w head

structure PlatformImage (scope : BorrowScope) (root : CPU) (image : List (Array UInt8))
    (base : Addr) (count : Nat) where
  text : CallerText image base count root
  hold : ∀ p, (⟨base, count⟩ : Region).Contains p → scope.protected p
  fixed : ∀ p, (⟨base, count⟩ : Region).Contains p → ¬scope.exclusive p
  decoded : ∀ m : Machine, DecodeProfile m → ∀ i < image.length,
    ChunkImageDecodeAt nativeInstruction decodeNative image m i
  safe : ∀ r, PlatformRegister r → image.all
    (fun bytes => (decodeNative bytes).any (fun op => decide (nativeTarget op ≠ some r ∧ bytes.size = op.width))) = true

theorem PlatformImage.site {scope root image base count p} (source : PlatformImage scope root image base count)
    (atPC : ParcelStart image base p) : Nonempty (PlatformSite scope root p) := by
  obtain ⟨left, bytes, right, shape, pc⟩ := atPC
  have member : bytes ∈ image := by rw [shape]; exact List.mem_append_right _ List.mem_cons_self
  have cert := List.all_eq_true.mp (source.safe 3 (.inl rfl)) bytes member
  cases found : decodeNative bytes with
  | none => simp [found] at cert
  | some op =>
    have good : nativeTarget op ≠ some 3 ∧ bytes.size = op.width :=
      of_decide_eq_true (by simpa only [found, Option.any_some] using cert)
    have size := good.2
    let parcel : DecodedBytes decodeNative NativeOp.width image 0 (byteLength left) op :=
      ⟨left, bytes, right, shape, (Nat.zero_add _).symm, found, size⟩
    refine ⟨⟨image, base, count, source.text, byteLength left, op, pc, parcel, source.hold, source.fixed, ?_, ?_⟩⟩
    · intro m profile
      apply source.decoded m profile
      change left.length < image.length
      rw [shape]
      simp
    · intro r held
      have ok := List.all_eq_true.mp (source.safe r held) bytes member
      have good : nativeTarget op ≠ some r ∧ bytes.size = op.width :=
        of_decide_eq_true (by simpa only [found, Option.any_some] using ok)
      exact good.1

end Crypto.Ed25519.Verify.RISCV64
