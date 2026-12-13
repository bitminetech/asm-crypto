import Proofs.Ed25519Verify.RISCV64DecoderSites
import Proofs.Ed25519PointDecode.RISCV64PublicParts

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)
open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.PointDecode.RISCV64 (Control stageAt stageCode candidateStages)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def inSequence (code : List Op) (chunks : List (Array UInt8)) : Prop :=
  code.map Op.width = chunks.map Array.size ∧ code.dropLast.all Op.linear = true

theorem sequence_parcels {image pre chunks tail : List (Array UInt8)} {code : List Op}
    {base : Addr} {s : CPU} (partition : image = pre ++ chunks ++ tail)
    (entry : s.pc = base + BitVec.ofNat 64 (byteLength pre)) (shape : inSequence code chunks) :
    ∀ e ∈ observePolyCode code s, ∀ p w, e.head? = some (.fetch p w) → ParcelStart image base p := by
  induction code generalizing s pre chunks with
  | nil => simp [observePolyCode]
  | cons op rest ih =>
    obtain ⟨sizes, straight⟩ := shape
    cases chunks with
    | nil => simp at sizes
    | cons chunk more =>
      obtain ⟨size, restSize⟩ : op.width = chunk.size ∧ rest.map Op.width = more.map Array.size := by
        simpa only [List.map_cons, List.cons.injEq] using sizes
      intro e found p w head
      rw [observePolyCode] at found
      rcases List.mem_cons.mp found with rfl | later
      · rw [polyAccessHead] at head
        cases head
        exact ⟨pre, chunk, more ++ tail, by simpa only [List.cons_append, List.append_assoc] using partition, entry⟩
      · have nonempty : rest ≠ [] := by intro gone; subst rest; simp [observePolyCode] at later
        have drop : (op :: rest).dropLast = op :: rest.dropLast := by
          cases rest <;> simp at nonempty ⊢
        rw [drop, List.all_cons, Bool.and_eq_true] at straight
        have next : (op.step s).pc = base + BitVec.ofNat 64 (byteLength (pre ++ [chunk])) := by
          rw [op.linear_pc straight.1, entry, size, BitVec.add_assoc, ← BitVec.ofNat_add]
          simp [byteLength]
        exact ih (pre := pre ++ [chunk]) (chunks := more) (by simpa only [List.cons_append, List.append_assoc] using partition)
          next ⟨restSize, straight.2⟩ e later p w head

theorem window_parcels {image : List (Array UInt8)} {code : List Op}
    {base : Addr} {s : CPU} (idx : Nat)
    (entry : s.pc = base + BitVec.ofNat 64 (byteLength (image.take idx)))
    (shape : inSequence code ((image.drop idx).take code.length)) :
    ∀ e ∈ observePolyCode code s, ∀ p w, e.head? = some (.fetch p w) → ParcelStart image base p := by
  have partition : image = image.take idx ++ (image.drop idx).take code.length ++
      (image.drop idx).drop code.length := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  exact sequence_parcels partition entry shape

private def controlIndex : Control → Nat
  | .entry => 0
  | .words => 26
  | .top => 29
  | .low => 31
  | .initialize => 33
  | .selectDirect => 113
  | .first => 114
  | .second => 130
  | .selectCorrected => 151
  | .nonzero => 155
  | .negativeZero => 163
  | .parity => 164
  | .output => 174
  | .success => 199
  | .reject => 201
  | .leave => 202

theorem control_parcels (f : Control) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 f.offset) :
    ∀ e ∈ observePolyCode f.code s, ∀ p w, e.head? = some (.fetch p w) →
      ParcelStart Crypto.Ed25519.PointDecode.RISCV64.instructions base p := by
  apply window_parcels (controlIndex f)
  · have offset : byteLength (Crypto.Ed25519.PointDecode.RISCV64.instructions.take (controlIndex f)) = f.offset := by
      cases f <;> decide +kernel
    simpa only [offset] using pc
  · cases f <;> unfold inSequence <;> decide +kernel

end Crypto.Ed25519.Verify.RISCV64
