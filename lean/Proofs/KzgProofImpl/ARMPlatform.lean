import Proofs.KzgEvaluate.ARMPlatform
import Proofs.KzgQuotientInDomain.ARMPlatform
import Proofs.KzgBatchInverse.ARMPlatform
import Proofs.KzgProofImpl.ARMSecond
import Proofs.BlsG1Uncompress.ARMPlatformScan
import Proofs.BlsG1Double.ARMPlatform
import Proofs.BlsG1Compress.ARMPlatform
import Proofs.BlsG1Mul.ARMStandardDoubleView

set_option maxRecDepth 22000
set_option maxHeartbeats 7500000

namespace Crypto.Kzg.ProofImpl.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.BlsG1Uncompress.ARM64 (keepsPlatform frame_checked fetched_checked)
open Crypto.Poly1305.ARM64 (decodeAt routineImage)
open Crypto.Kzg.ProofImpl.Image (arm64Instructions)
open Crypto.BlsG1Double.ARM64 (protectedRegister)

private theorem main_platform :
    (routineImage arm64Instructions 0#64).code.length = 4 * 96 ∧
    ∀ i : Fin 96, ((Crypto.Poly1305.ARM64.decodeAt (routineImage arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

private theorem sub_platform :
    (routineImage Crypto.Kzg.FrSub.arm64Instructions 0#64).code.length = 4 * 24 ∧
    ∀ i : Fin 24, ((Crypto.Poly1305.ARM64.decodeAt (routineImage Crypto.Kzg.FrSub.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel

private theorem domain_platform :
    (routineImage Crypto.Kzg.Domain.Qualified.arm64Instructions 0#64).code.length = 4 * 22 ∧
    ∀ i : Fin 22, ((Crypto.Poly1305.ARM64.decodeAt (routineImage Crypto.Kzg.Domain.Qualified.arm64Instructions) (4 * i.val)).map keepsPlatform).getD true = true := by
  constructor <;> decide +kernel


open Arm64 (Program)
open Crypto.KzgBitReversal.ARM64 (variableShift)

private def safeReversal (op : Instr) := keepsPlatform op || decide (op = variableShift)

private theorem safeFrame (s : State) (op : Instr) (ok : safeReversal op = true) :
    RegisterFrame protectedRegister s (Crypto.ChaCha20.ARM64.execute op s) := by
  simp only [safeReversal,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with ordinary | rfl
  · exact frame_checked s op ordinary
  refine ⟨?_,rfl,rfl,rfl⟩
  intro i hi
  have e : i = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp hi)
  rw [e]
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
    (routineImage bytes base).fetch pc = Crypto.Poly1305.ARM64.decodeAt (routineImage bytes) (pc - base).toNat := rfl

private theorem reversal_checked (bytes : List (Array UInt8)) (base pc : Address) (op : Instr) (count : Nat)
    (size : (routineImage bytes 0#64).code.length = 4 * count)
    (certificate : ∀ j : Fin count,
      ((Crypto.Poly1305.ARM64.decodeAt (routineImage bytes) (4 * j.val)).map safeReversal).getD true = true)
    (fetched : (routineImage bytes base).fetch pc = some op) : safeReversal op = true := by
  have ⟨aligned, fits⟩ := fetch_extent (routineImage bytes base) pc op fetched
  change (pc - base).toNat % 4 = 0 at aligned
  change (pc - base).toNat < (routineImage bytes 0#64).code.length at fits
  rw [size] at fits
  let j : Fin count := ⟨(pc - base).toNat / 4, by omega⟩
  have byteOffset : 4 * j.val = (pc - base).toNat := by change 4 * ((pc - base).toNat / 4) = _; omega
  have checked := certificate j
  have atSite := (image_fetch bytes base pc).symm.trans fetched
  simpa only [byteOffset, atSite, Option.map_some, Option.getD_some] using checked

private theorem reversal_platform :
    (routineImage Crypto.KzgBitReversal.arm64Instructions 0#64).code.length = 4 * 26 ∧
    ∀ i : Fin 26, ((Crypto.Poly1305.ARM64.decodeAt (routineImage Crypto.KzgBitReversal.arm64Instructions) (4 * i.val)).map safeReversal).getD true = true := by
  constructor <;> decide +kernel

theorem path_platform {base : Address} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events t) : RegisterFrame protectedRegister s t := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | @step s _ op image _ allowed live atPC fetched tail ih =>
    apply RegisterFrame.trans _ ih
    cases image with
    | main => exact frame_checked s op (fetched_checked arm64Instructions base s.pc op 96
        main_platform.1 main_platform.2 atPC)
    | sub => exact frame_checked s op (fetched_checked Crypto.Kzg.FrSub.arm64Instructions (subBase base) s.pc op 24
        sub_platform.1 sub_platform.2 atPC)
    | eval i =>
      exact Evaluate.ARM64.path_platform (base := evalBase base)
        (.step (routine := i) allowed live atPC fetched (.nil _ tail.first_running))
    | hit i =>
      exact QuotientInDomain.ARM64.path_platform (base := hitBase base)
        (.step (routine := i) allowed live atPC fetched (.nil _ tail.first_running))
    | linear i =>
      cases i with
      | main =>
        exact (G1Lincomb.ARM64.main_walk (base := linearBase base)
          (.step (routine := ()) allowed live atPC fetched (.nil _ tail.first_running))).2
      | scalar j =>
        exact (G1Lincomb.ARM64.scalar_walk (base := linearBase base)
          (.step (routine := j) allowed live atPC fetched (.nil _ tail.first_running))).2
      | add j =>
        exact Crypto.BlsG1Add.Standard.ARM64.family_platform
          (base := G1Lincomb.ARM64.receiver (linearBase base) .sum)
          (.step (routine := j) allowed live atPC fetched (.nil _ tail.first_running))
    | domain code =>
      cases code with
      | domain => exact frame_checked s op (fetched_checked Crypto.Kzg.Domain.Qualified.arm64Instructions (domainBase base) s.pc op 22
          domain_platform.1 domain_platform.2 atPC)
      | reversal => exact safeFrame s op (reversal_checked Crypto.KzgBitReversal.arm64Instructions (Crypto.Kzg.Domain.Qualified.ARM64.reversalBase (domainBase base)) s.pc op 26
          reversal_platform.1 reversal_platform.2 atPC)

      | roots r =>
        exact Crypto.Kzg.RootsOfUnity.Qualified.ARM64.path_preserves_platform
          (base := Crypto.Kzg.Domain.Qualified.ARM64.rootsBase (domainBase base))
          (.step (routine := r) allowed live atPC fetched (.nil _ tail.first_running))
    | batch i =>
      exact BatchInverse.ARM64.path_platform (base := batchBase base)
        (.step (routine := i) allowed live atPC fetched (.nil _ tail.first_running))

end Crypto.Kzg.ProofImpl.ARM64
