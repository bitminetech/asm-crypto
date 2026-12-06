import Proofs.KzgCellChallenge.ARMRecordLoop
import Proofs.KzgCellChallenge.ARMCalls
import Proofs.KzgChallenge.ARMPlatform

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame preservesRegisters)
open Crypto.Kzg.Challenge.ARM64 (keepPlatformRegister)
open Crypto.HMACSHA256.ARM64 (restoreCode)

attribute [local irreducible] copyBlocks

theorem commitments_platform (s : State) (n : Nat) :
    RegisterFrame keepPlatformRegister s (commitmentTurns n s) := by
  induction n with
  | zero => exact .refl _ _
  | succ n ih =>
    let prev := commitmentTurns n s
    have guard := decoded_register_frame keepPlatformRegister (test .commitments) prev (by decide +kernel)
    have body := decoded_register_frame keepPlatformRegister commitmentBody (runDecoded (test .commitments) prev) (by decide +kernel)
    exact ih.trans (guard.trans body)

theorem cell_copy_platform (s : State) (n : Nat) :
    RegisterFrame keepPlatformRegister s (copyBlocks s n) := by
  induction n with
  | zero =>
    rw [copyBlocks]
    exact .refl _ _
  | succ n ih =>
    rw [copyBlocks]
    exact ih.trans (decoded_register_frame keepPlatformRegister cellPair (copyBlocks s n) (by decide +kernel))

theorem record_platform (s : State) : RegisterFrame keepPlatformRegister s (afterRecord s) := by
  have indices := decoded_register_frame keepPlatformRegister cellStartCode s (by decide +kernel)
  have payload := cell_copy_platform (afterIndices s) 128
  have load := decoded_register_frame keepPlatformRegister loadProof (afterPayload s) (by decide +kernel)
  have proof := decoded_register_frame keepPlatformRegister copyFixed48 (afterProofLoad s) (by decide +kernel)
  have tail := decoded_register_frame keepPlatformRegister (advance .cells) (afterProof s) (by decide +kernel)
  exact (((indices.trans payload).trans load).trans proof).trans tail

theorem record_loop_platform (s : State) (n : Nat) :
    RegisterFrame keepPlatformRegister s (recordTurns s n) := by
  induction n with
  | zero => exact .refl _ _
  | succ n ih =>
    let prev := recordTurns s n
    have guard := decoded_register_frame keepPlatformRegister (test .cells) prev (by decide +kernel)
    exact ih.trans (guard.trans (record_platform (runDecoded (test .cells) prev)))

theorem arguments_platform (site : CallSite) (s : State) :
    RegisterFrame keepPlatformRegister s (site.argState s) := by
  rw [← argument_effect]
  apply decoded_register_frame
  cases site <;> decide +kernel

theorem call_entry_platform (site : CallSite) (image : Image) (base : Word) (s : State) :
    RegisterFrame keepPlatformRegister s (site.entry image base s) := by
  apply (arguments_platform site s).trans
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r held
  have same : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp held)
  subst r
  simp [CallSite.entry, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.lr]

end Crypto.Kzg.CellChallenge.ARM64
