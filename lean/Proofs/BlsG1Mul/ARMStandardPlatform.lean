import Proofs.BlsG1Mul.ARMStandardView
import Proofs.BlsG1Add.ARMStandardPlatform
import Proofs.BlsG1Double.ARMPlatform
import Proofs.AES128CTR.ARM64LinkedSlice

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

namespace Crypto.BlsG1Mul.ARM64.Standard

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (decodeAt routineImage call_state)
open Crypto.AES128CTR.ARM64 (RegisterFrame instruction_register_frame preservesRegisters)
open Crypto.BlsG1Double.ARM64 (protectedRegister)
open Crypto.ChaCha20.ARM64 (execute)

def specialShift : Instr := .dataProc2 .W64 .LSRV (.gpr 10#5) (.gpr 10#5) (.gpr 21#5)
def preservesPlatform (op : Instr) : Bool :=
  Crypto.BlsG1Add.Standard.ARM64.preservesPlatform op || decide (op = specialShift)

def doubleImage : Crypto.BlsG1Double.Standard.ARM64.Image → Crypto.BlsG1Add.Standard.ARM64.Image
  | .wrapper => .double
  | .add => .add
  | .sub => .sub
  | .mul => .mul

def platformChunks : Image → List (Array UInt8)
  | .wrapper => Crypto.BlsG1MulStandardImage.arm64Instructions
  | .add image => Crypto.BlsG1Add.Standard.ARM64.platformChunks image
  | .double image => Crypto.BlsG1Add.Standard.ARM64.platformChunks (doubleImage image)

def checkedPlatform (image : Image) : Bool :=
  (platformChunks image).all (fun bytes => bytes.size == 4 &&
    ((Crypto.Keccak256.ARM64.decodeChunk bytes).map preservesPlatform).getD true)

private theorem wrapper_platform : checkedPlatform .wrapper = true := by decide +kernel

theorem image_platform (image : Image) : checkedPlatform image = true := by
  cases image with
  | wrapper => exact wrapper_platform
  | add image =>
    apply List.all_eq_true.mpr
    intro bytes hit
    have h := List.all_eq_true.mp (Crypto.BlsG1Add.Standard.ARM64.image_platform image) bytes hit
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    cases e : Crypto.Keccak256.ARM64.decodeChunk bytes <;>
      simp_all [preservesPlatform]
  | double image =>
    apply List.all_eq_true.mpr
    intro bytes hit
    have h := List.all_eq_true.mp (Crypto.BlsG1Add.Standard.ARM64.image_platform (doubleImage image)) bytes hit
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    cases e : Crypto.Keccak256.ARM64.decodeChunk bytes <;>
      simp_all [preservesPlatform]

private theorem image_code (image : Image) (base : Word) :
    (image.program base).code = (routineImage (platformChunks image) 0#64).code := by
  cases image with
  | wrapper => simp only [Image.program, program, platformChunks, routineImage, HMACSHA256.ARM64.programAt]
  | add image =>
    cases image <;> simp only [Image.program, Crypto.BlsG1Add.Standard.ARM64.Image.program,
      Crypto.BlsG1Add.Standard.ARM64.program, Crypto.BlsG1Add.ARM64.selectProgram,
      BlsFpAdd.ARM64.Standard.program, BlsFpSub.ARM64.Standard.program, BlsFpMul.ARM64.StandardPublic.program,
      platformChunks, Crypto.BlsG1Add.Standard.ARM64.platformChunks, routineImage, HMACSHA256.ARM64.programAt]
  | double image =>
    cases image <;> simp only [Image.program, Crypto.BlsG1Double.Standard.ARM64.Image.program,
      BlsFpAdd.ARM64.Standard.program, BlsFpSub.ARM64.Standard.program, BlsFpMul.ARM64.StandardPublic.program,
      platformChunks, doubleImage, Crypto.BlsG1Add.Standard.ARM64.platformChunks, routineImage, HMACSHA256.ARM64.programAt]

private def firstWord : List (BitVec 8) → Option (BitVec 32)
  | a :: b :: c :: d :: _ => some (d ++ c ++ b ++ a)
  | _ => none

private theorem first_take (bytes : List (BitVec 8)) :
    firstWord (bytes.take 4) = firstWord bytes := by
  rcases bytes with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩ <;> rfl

private theorem decode_slice (full one : Arm64.Program) (off : Nat)
    (aligned : off % 4 = 0)
    (raw : ((full.code.drop off).take 4) = one.code) :
    (full.readWordOff off).bind Arm64.decode = (one.readWordOff 0).bind Arm64.decode := by
  unfold Arm64.Program.readWordOff
  simp only [aligned, Nat.zero_mod, ne_eq, not_true_eq_false, if_false, List.drop_zero]
  change (firstWord (full.code.drop off)).bind Arm64.decode = (firstWord one.code).bind Arm64.decode
  rw [← first_take, raw]

private theorem site_platform {image : Image} {base pc : Word} {op : Instr}
    (site : (image.program base).fetch pc = some op) : preservesPlatform op = true := by
  unfold Arm64.Program.fetch at site
  split at site
  · contradiction
  generalize hOff : (pc - (image.program base).base).toNat = off at site
  have decoded : (((image.program base).readWordOff off).bind Arm64.decode) = some op := site
  unfold Arm64.Program.readWordOff at site
  split at site
  · contradiction
  rename_i align
  have aligned : off % 4 = 0 := by omega
  let bytes := platformChunks image
  have valid (chunk : Array UInt8) (hit : chunk ∈ bytes) : chunk.size = 4 := by
    have check := List.all_eq_true.mp (image_platform image) chunk hit
    simp only [Bool.and_eq_true, beq_iff_eq] at check
    exact check.1
  have raw : (((image.program base).code.drop off).take 4) =
      (routineImage ((bytes.drop (off/4)).take 1) 0#64).code := by
    rw [image_code image base]
    exact Crypto.AES128CTR.ARM64.routine_slice_code bytes off 1 aligned valid
  have found := (decode_slice _ _ off aligned raw).symm.trans decoded
  cases atIndex : bytes.drop (off/4) with
  | nil =>
    rw [atIndex] at found
    contradiction
  | cons chunk tail =>
    have member : chunk ∈ bytes := List.mem_of_mem_drop (by rw [atIndex]; exact List.mem_cons_self ..)
    have actual : Crypto.Keccak256.ARM64.decodeChunk chunk = some op := by
      rw [atIndex] at found
      change (((routineImage [chunk] 0#64).readWordOff 0).bind Arm64.decode) = some op at found
      simpa [Crypto.Keccak256.ARM64.decodeChunk, routineImage, HMACSHA256.ARM64.decodeAt,
        HMACSHA256.ARM64.programAt] using found
    have check := List.all_eq_true.mp (image_platform image) chunk member
    simp only [Bool.and_eq_true, actual, Option.map_some, Option.getD_some] at check
    exact check.2

private theorem platform_step {op : Instr} (safe : preservesPlatform op = true) (s : State) :
    RegisterFrame protectedRegister s (execute op s) := by
  by_cases special : op = .dataProc2 .W64 .LSRV (.gpr 10#5) (.gpr 10#5) (.gpr 21#5)
  · subst op
    refine ⟨?_, rfl, rfl, rfl⟩
    intro r asked
    have exactReg : r = 18#5 := BitVec.eq_of_toNat_eq (by simpa [protectedRegister] using asked)
    subst r
    simp (config := {decide := true}) [execute, Arm64.execInstWithSvc, Arm64.execDataProc2,
      Arm64.State.advancePC, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]
  · have safeOld : Crypto.BlsG1Add.Standard.ARM64.preservesPlatform op = true := by
      simpa [preservesPlatform, specialShift, special] using safe
    by_cases isNop : op = .nop
    · subst op
      exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
    · by_cases call : ∃ d, op = .bl d
      · obtain ⟨d, rfl⟩ := call
        rw [call_state]
        refine ⟨?_, rfl, rfl, rfl⟩
        intro r asked
        have exactReg : r = 18#5 := BitVec.eq_of_toNat_eq (by simpa [protectedRegister] using asked)
        subst r
        simp (config := {decide := true}) [Arm64.State.setPC, Arm64.State.writeReg64,
          Arm64.State.readReg64, Arm64.RegFile.read, Arm64.RegFile.write]
      · have check : preservesRegisters protectedRegister op = true := by
          cases op
          all_goals first
            | exact safeOld
            | exact (isNop rfl).elim
            | exact (call ⟨_,rfl⟩).elim
        exact instruction_register_frame protectedRegister s op check

theorem family_platform {base : Word} {s t : State} {events : List InstructionObservation}
    (path : LinkedExecution base s events t) : RegisterFrame protectedRegister s t := by
  induction path with
  | nil => exact .refl _ _
  | @step s out op image obs _ _ site _ _ ih =>
    have safe : preservesPlatform op = true := site_platform (image := image) (base := base) site
    exact (platform_step safe s).trans ih

#print axioms family_platform
end Crypto.BlsG1Mul.ARM64.Standard
