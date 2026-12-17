import Proofs.KzgComputeBlobKzgProof.X86Admission
open private realize from Proofs.KzgValidateG1.X86Equal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Crypto.KzgValidateG1.X86_64

open X86 Crypto.Baseline
open Crypto.BlsKeyValidatePoint.X86_64 (SamePublic)
open Crypto.BlsG1Uncompress.X86_64 (callerPoint callerEncoded)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.X86_64 (byteView)
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsG1Mul.Standard.X86_64 (clipped_scoped)
open Crypto.BlsKeyValidatePoint.X86_64 (byteView_cells)
open Crypto.BlsG1InSubgroup.X86_64 (read_word_of_frame)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

theorem validation_pair {base : Val} (a b : Caller base) (left : a.Environment) (right : b.Environment)
    (same : SameCaller a b) :
    ∃ u v events, Scheduled a left events u ∧ Scheduled b right events v ∧
      events.length ≤ instructionBound a.adx ∧ CallerResult a u ∧ CallerResult b v ∧
      (∀ e ∈ events, CallAccess (scopeAt a.adx base a.cpu) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      (∀ e ∈ events, CallAccess (scopeAt b.adx base b.cpu) (ReportedAccess e.1 e.2.1 e.2.2)) := by
  have fast := same.1
  cases a with
  | mk adxA a outerA resA =>
    cases b with
    | mk adxB b outerB resB =>
      change adxA = adxB at fast
      subst adxB
      obtain ⟨es,_,_,runA,runB,bound,valueA,valueB⟩ := paired_serial resA resB same.2
      obtain ⟨outA,schedA,valA,accessA⟩ := realize _ left runA valueA
      obtain ⟨outB,schedB,valB,accessB⟩ := realize _ right runB valueB
      exact ⟨outA,outB,es,schedA,schedB,bound,valA,valB,accessA,accessB⟩

#print axioms validation_pair
end Crypto.KzgValidateG1.X86_64
