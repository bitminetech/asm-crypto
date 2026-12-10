import Proofs.BlsG1Mul.ARMStandardPlatform
import Proofs.BlsG1InSubgroup.ARMLinked

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (decodeAt routineImage call_state)
open Crypto.AES128CTR.ARM64 (RegisterFrame instruction_register_frame preservesRegisters)
open Crypto.BlsG1Double.ARM64 (protectedRegister)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsG1Mul.ARM64.Standard (preservesPlatform specialShift)

def platformChunks : ImageKind → List (Array UInt8)
  | .wrapper => Crypto.BlsG1InSubgroup.Image.arm64Instructions
  | .scalar image => BlsG1Mul.ARM64.Standard.platformChunks image
  | .product => BlsFpMul.Standard.arm64Instructions
  | .sum => BlsFpAdd.StandardImage.arm64Instructions

def checkedPlatform (image : ImageKind) : Bool :=
  (platformChunks image).all (fun bytes => bytes.size == 4 &&
    ((Crypto.Keccak256.ARM64.decodeChunk bytes).map preservesPlatform).getD true)

theorem image_platform (image : ImageKind) : checkedPlatform image = true := by
  cases image with
  | wrapper => decide +kernel
  | scalar i => exact BlsG1Mul.ARM64.Standard.image_platform i
  | product => decide +kernel
  | sum => decide +kernel

private theorem image_code (image : ImageKind) (base : Word) :
    (wrapperImageAt base image).code = (routineImage (platformChunks image) 0#64).code := by
  cases image with
  | wrapper => rfl
  | product => rfl
  | sum => rfl
  | scalar i =>
    cases i with
    | wrapper => simp only [wrapperImageAt, BlsG1Mul.ARM64.Standard.Image.program,
        BlsG1Mul.ARM64.Standard.program, platformChunks, BlsG1Mul.ARM64.Standard.platformChunks,
        routineImage, HMACSHA256.ARM64.programAt]
    | add image =>
      cases image <;> simp only [wrapperImageAt, BlsG1Mul.ARM64.Standard.Image.program,
        BlsG1Add.Standard.ARM64.Image.program, BlsG1Add.Standard.ARM64.program,
        BlsG1Add.ARM64.selectProgram, BlsFpAdd.ARM64.Standard.program, BlsFpSub.ARM64.Standard.program,
        BlsFpMul.ARM64.StandardPublic.program, platformChunks, BlsG1Mul.ARM64.Standard.platformChunks,
        BlsG1Add.Standard.ARM64.platformChunks, routineImage, HMACSHA256.ARM64.programAt]
    | double image =>
      cases image <;> simp only [wrapperImageAt, BlsG1Mul.ARM64.Standard.Image.program,
        BlsG1Double.Standard.ARM64.Image.program, BlsG1Double.Standard.ARM64.program,
        BlsFpAdd.ARM64.Standard.program, BlsFpSub.ARM64.Standard.program, BlsFpMul.ARM64.StandardPublic.program,
        platformChunks, BlsG1Mul.ARM64.Standard.platformChunks, BlsG1Mul.ARM64.Standard.doubleImage,
        BlsG1Add.Standard.ARM64.platformChunks, routineImage, HMACSHA256.ARM64.programAt]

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

private theorem site_platform {image : ImageKind} {base pc : Word} {op : Instr}
    (site : (wrapperImageAt base image).fetch pc = some op) : preservesPlatform op = true := by
  unfold Arm64.Program.fetch at site
  split at site
  · contradiction
  generalize hOff : (pc - (wrapperImageAt base image).base).toNat = off at site
  have decoded : (((wrapperImageAt base image).readWordOff off).bind Arm64.decode) = some op := site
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
  have raw : (((wrapperImageAt base image).code.drop off).take 4) =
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
    (path : LinkedExecution (wrapperImageAt base) s events t) : RegisterFrame protectedRegister s t := by
  induction path with
  | nil => exact .refl _ _
  | @step s out op image obs _ _ site _ _ ih =>
    have safe : preservesPlatform op = true := site_platform (image := image) (base := base) site
    exact (platform_step safe s).trans ih

#print axioms family_platform
end Crypto.BlsG1InSubgroup.ARM64
