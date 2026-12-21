import Proofs.KzgRecoverCellsAndKzgProofs.ARMDuplicatePlan
import Proofs.KzgRecoverCellsAndKzgProofs.Transforms
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Spectral

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

open Crypto.BlsFp12Conjugate.ARM64 (move)

open Transforms (Step)

def call : Step → CellRoutine.Call
  | .forward => ⟨768,"crypto_kzg_fft",-12784⟩
  | .numerator => ⟨864,"crypto_kzg_fft",-12784⟩
  | .shift => ⟨884,"crypto_kzg_coset_fft",-12224⟩
  | .denominator => ⟨932,"crypto_kzg_coset_fft",-12224⟩
  | .restore => ⟨1044,"crypto_kzg_coset_fft",-12224⟩

def offset : Step → Nat
  | .forward => 752
  | .numerator => 848
  | .shift => 868
  | .denominator => 916
  | .restore => 1028

def code : Step → List Instr
  | .forward => [move .x0 .x28,.adr false .x1 11452,
    .addSubImm .W64 .ADD .x2 .x22 128 true,.adr false .x3 (-13644#64)]
  | .numerator => [move .x0 .x26,.adr false .x1 11356,
    .addSubImm .W64 .ADD .x2 .x22 128 true,.adr false .x3 (-13732#64)]
  | .shift => [move .x0 .x26,.adr false .x1 11336,
    .addSubImm .W64 .ADD .x2 .x22 128 true,.adr false .x3 (-13760#64)]
  | .denominator => [move .x0 .x28,.adr false .x1 11288,
    .addSubImm .W64 .ADD .x2 .x22 128 true,.adr false .x3 (-13808#64)]
  | .restore => [move .x0 .x26,.adr false .x1 11176,
    .addSubImm .W64 .ADD .x2 .x22 128 true,.adr false .x3 (-13912#64)]

def checked (b : Step) :=
  checkStraightLine (Calls.program .recover) (offset b) (code b)

theorem linked (b : Step) : checked b = true := by
  cases b <;> decide +kernel

theorem member (b : Step) : call b ∈ Calls.calls .recover := by
  cases b <;> decide +kernel

def Grants (_c : Context) (b : Step) (s : State) :=
  (runDecoded (code b) s).status = .Running

theorem replay {c : Context} (b : Step) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (decodedEvents (code b) s) (runDecoded (code b) s) := by
  exact Placed.sequence (instructions := code b) (start := offset b)
    (linked b) pc image grants

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Spectral
