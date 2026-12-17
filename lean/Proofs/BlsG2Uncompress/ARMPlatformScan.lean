import Proofs.BlsG2Uncompress.ARMScheduled
import Proofs.BlsFpSqrt.ARMABI

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution test_bit_step)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters instruction_register_frame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt routineImage call_state)
open Crypto.BlsFpPow.ARM64 (shiftWord)

def keep18 (i : Nat) : Bool := i == 18
private def extraCall : Instr → Bool | .bl _ => true | _ => false
private def extraBit : Instr → Bool | .tbz .. => true | _ => false

def keepsPlatform (op : Instr) : Bool :=
  decide (op = .nop) || (preservesRegisters keep18 op || (extraCall op || (extraBit op || decide (op = shiftWord))))

private theorem selected (r : BitVec 5) (chosen : keep18 r.toNat = true) : r = 18#5 :=
  BitVec.eq_of_toNat_eq (beq_iff_eq.mp chosen)

theorem frame_checked (s : State) (op : Instr) (checked : keepsPlatform op = true) : Platform s (execute op s) := by
  rcases Bool.or_eq_true_iff.mp checked with nop | checked
  · cases (of_decide_eq_true nop)
    exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
  rcases Bool.or_eq_true_iff.mp checked with ordinary | extra
  · exact instruction_register_frame _ _ _ ordinary
  · rcases Bool.or_eq_true_iff.mp extra with call | more
    · cases op <;> simp only [extraCall, Bool.false_eq_true] at call
      rw [call_state]
      refine ⟨?_, rfl, rfl, rfl⟩
      intro r chosen
      rw [selected r chosen]
      rfl
    · rcases Bool.or_eq_true_iff.mp more with bit | shift
      · cases op <;> simp only [extraBit, Bool.false_eq_true] at bit
        rw [test_bit_step]
        split <;> exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
      · cases (of_decide_eq_true shift)
        refine ⟨?_, rfl, rfl, rfl⟩
        intro r chosen
        rw [selected r chosen]
        rfl

private theorem fetch_extent (program : Program) (pc : Address) (op : Instr)
    (fetched : program.fetch pc = some op) :
    let off := (pc - program.base).toNat
    off % 4 = 0 ∧ off < program.code.length := by
  unfold Program.fetch Program.readWordOff at fetched
  split at fetched
  · cases fetched
  · split at fetched
    · cases fetched
    · rename_i multiple
      dsimp only
      refine ⟨Classical.not_not.mp multiple, ?_⟩
      by_contra! past
      have empty := List.drop_eq_nil_iff.mpr past
      simp only [empty, Option.bind_none] at fetched
      cases fetched

private theorem image_fetch (bytes : List (Array UInt8)) (base pc : Address) :
    (routineImage bytes base).fetch pc = decodeAt (routineImage bytes) (pc - base).toNat := rfl

theorem fetched_checked (bytes : List (Array UInt8)) (base pc : Address) (op : Instr) (count : Nat)
    (size : (routineImage bytes 0#64).code.length = 4 * count)
    (certificate : ∀ j : Fin count,
      ((decodeAt (routineImage bytes) (4 * j.val)).map keepsPlatform).getD true = true)
    (fetched : (routineImage bytes base).fetch pc = some op) : keepsPlatform op = true := by
  have ⟨aligned, fits⟩ := fetch_extent (routineImage bytes base) pc op fetched
  change (pc - base).toNat % 4 = 0 at aligned
  change (pc - base).toNat < (routineImage bytes 0#64).code.length at fits
  rw [size] at fits
  let j : Fin count := ⟨(pc - base).toNat / 4, by omega⟩
  have byteOffset : 4 * j.val = (pc - base).toNat := by change 4 * ((pc - base).toNat / 4) = _; omega
  have checked := certificate j
  have atSite := (image_fetch bytes base pc).symm.trans fetched
  simpa only [byteOffset, atSite, Option.map_some, Option.getD_some] using checked

set_option maxRecDepth 40000 in
set_option maxHeartbeats 18000000 in
theorem parser_certificate :
    (routineImage Crypto.BlsFpFromBytes.Standard.arm64Instructions 0#64).code.length = 4 * 54 ∧
      ∀ i : Fin 54, ((decodeAt (routineImage Crypto.BlsFpFromBytes.Standard.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 18000000 in
theorem product_certificate :
    (routineImage Crypto.BlsFpMul.Standard.arm64Instructions 0#64).code.length = 4 * 456 ∧
      ∀ i : Fin 456, ((decodeAt (routineImage Crypto.BlsFpMul.Standard.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 18000000 in
theorem addition_certificate :
    (routineImage Crypto.BlsFpAdd.StandardImage.arm64Instructions 0#64).code.length = 4 * 39 ∧
      ∀ i : Fin 39, ((decodeAt (routineImage Crypto.BlsFpAdd.StandardImage.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 18000000 in
theorem sign_certificate :
    (routineImage Crypto.BlsFpSignBit.Standard.arm64Instructions 0#64).code.length = 4 * 41 ∧
      ∀ i : Fin 41, ((decodeAt (routineImage Crypto.BlsFpSignBit.Standard.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 18000000 in
theorem canonical_certificate :
    (routineImage Crypto.BlsFpCanonical.Standard.arm64Instructions 0#64).code.length = 4 * 23 ∧
      ∀ i : Fin 23, ((decodeAt (routineImage Crypto.BlsFpCanonical.Standard.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel


set_option maxRecDepth 65000
set_option maxHeartbeats 45000000
theorem wrapper_certificate :
    (routineImage arm64Instructions 0#64).code.length = 4 * 197 ∧
      ∀ i : Fin 197, ((decodeAt (routineImage arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  decide +kernel

theorem square_certificate :
    (routineImage BlsFp2SquareStandard.Image.arm64Instructions 0#64).code.length = 4 * 38 ∧
      ∀ i : Fin 38, ((decodeAt (routineImage BlsFp2SquareStandard.Image.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  decide +kernel

theorem sub_certificate :
    (routineImage BlsFpSub.StandardImage.arm64Instructions 0#64).code.length = 4 * 38 ∧
      ∀ i : Fin 38, ((decodeAt (routineImage BlsFpSub.StandardImage.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  decide +kernel

theorem add_certificate :
    (routineImage BlsFp2AddStandard.Image.arm64Instructions 0#64).code.length = 4 * 16 ∧
      ∀ i : Fin 16, ((decodeAt (routineImage BlsFp2AddStandard.Image.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  decide +kernel

theorem signPair_certificate :
    (routineImage BlsFp2SignBit.arm64Instructions 0#64).code.length = 4 * 42 ∧
      ∀ i : Fin 42, ((decodeAt (routineImage BlsFp2SignBit.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  decide +kernel

theorem neg_certificate :
    (routineImage BlsFp2NegStandard.arm64Instructions 0#64).code.length = 4 * 60 ∧
      ∀ i : Fin 60, ((decodeAt (routineImage BlsFp2NegStandard.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  decide +kernel

#print axioms frame_checked
#print axioms fetched_checked
#print axioms parser_certificate
#print axioms product_certificate
#print axioms addition_certificate
#print axioms sign_certificate
#print axioms canonical_certificate
#print axioms wrapper_certificate
#print axioms square_certificate
#print axioms sub_certificate
#print axioms add_certificate
#print axioms signPair_certificate
#print axioms neg_certificate

end Crypto.BlsG2Uncompress.ARM64
