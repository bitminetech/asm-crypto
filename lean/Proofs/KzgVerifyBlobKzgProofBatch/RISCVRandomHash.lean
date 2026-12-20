import Proofs.KzgChallenge.HashDigest
import Proofs.KzgCellChallenge.HashCall
import Proofs.KzgChallenge.RISCVShaSchedule
import Proofs.HMACSHA256.RISCV64ShaEntry
import Proofs.HMACSHA256.RISCV64ShaTrace
import Proofs.RISCV64.CallResults

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash

open Crypto.RISCV64
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (ShaResources ShaCode establish_sha_entry shaAddress sha_execution_observations
  sha_instruction_events_public shaInstructionEvents ProgramExecution)
open Crypto.Kzg.Challenge (digest_matches)
open Crypto.Kzg.FrFromDigest (digestAt)

-- The reused segment interprets SHA at its exact reached address.
def hashSegment (base : Addr) : Addr :=
  base - BitVec.ofInt 64 Crypto.HMACSHA256.RISCV64.sha256Offset

theorem sha_relocated (base : Addr) :
    shaAddress (hashSegment base) = base := by
  unfold shaAddress hashSegment
  rw [BitVec.sub_add_cancel]

structure HashCall (base : Addr) (s out : CPU) (args : Crypto.Reference.ByteList) : Prop where
  result : digestAt out.mem (s.reg 11#5) = (Crypto.Reference.sha256 args).2
  returned : out.pc = s.reg 1#5
  status : out.reg 10#5 = 0
  stack : out.reg 2#5 = s.reg 2#5
  saved : savedRegisters out = savedRegisters s
  untouched : ∀ r ∈ untouchedABIRegs, out.reg r = s.reg r
  frame : ∀ p, ¬(callerStack s).Contains p → ¬(callerOutput s).Contains p → out.mem.cells p = s.mem.cells p

set_option maxHeartbeats 2000000 in
theorem execute_hash (base : Addr) (s : CPU) (args : Crypto.Reference.ByteList)
    (entry : CallerEntry base s args args.size) :
    ∃ out events, ProgramExecution (hashSegment base) s events out ∧
      events.length = callSteps args.bytes.size ∧ HashCall base s out args ∧
      CallerEntry base s args args.size ∧
      runUntilReturn base s (callSteps args.bytes.size) = some out ∧
      events = shaInstructionEvents (callCode args.bytes.size) s := by
  have placed : CallerEntry (shaAddress (hashSegment base)) s args args.size := by
    rw [sha_relocated]
    exact entry
  obtain ⟨out, returned, fetched, count⟩ := sha_execution_observations (hashSegment base) s _ _ placed
  obtain ⟨actual, actualRet, link, status, stack, saves, bytes, frame⟩ :=
    caller_sha256 base s _ _ entry
  rw [sha_relocated, actualRet] at returned
  have eq : out = actual := Option.some.inj returned.symm
  subst out
  obtain ⟨same, sameRun, data, _⟩ := caller_result base s _ _ entry
  rw [actualRet] at sameRun
  have sameCPU : actual = same := Option.some.inj sameRun
  exact ⟨actual, _, fetched, count, ⟨digest_matches _ _ _ bytes, link, status, stack, saves,
    sameCPU ▸ data.untouched, frame⟩, entry, actualRet, rfl⟩


theorem same_trace {base : Addr} {s t : CPU} {a b : Crypto.Reference.ByteList}
    (left : CallerEntry base s a a.size) (right : CallerEntry base t b b.size)
    (pub : SamePublicCall s t a b) :
    shaInstructionEvents (callCode a.bytes.size) s = shaInstructionEvents (callCode b.bytes.size) t :=
  sha_instruction_events_public _ _ _ _ _ _ _ left right pub

open Crypto.Baseline
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem schedule {base : Addr} {scope : BorrowScope} {args : Crypto.Reference.ByteList}
    {entry out : CPU} {sha : List (List Access)}
    (call : CallerEntry base entry args args.size)
    (returned : runUntilReturn base entry (callSteps args.bytes.size) = some out)
    (count : sha.length = callSteps args.bytes.size)
    (placement : CallerPlacement base entry args.size)
    (held : ∀ p, (callBorrow base entry args.size).protected p →
      scope.protected p)
    (env : MemorySchedule scope.protected) (timing : TimingProfile)
    (tick : Nat) (t : CPU) (agree : BorrowAgreement scope.protected entry t)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m t) :
    ∃ final result, runScheduled env timing tick m t sha.length =
      some (final, result, accessTrace (callCode args.bytes.size) entry,
        timing.runCost (callCode args.bytes.size) entry) ∧
      StateAgrees final result ∧ BorrowAgreement scope.protected out result ∧
      SystemRegistersAgree m final := by
  obtain ⟨serial, path, perms, _, _⟩ := sha_call_path call
  have exit := path.to_first_return perms (call_has_return args.bytes.size)
  rw [call_instruction_count] at exit
  have e : runUntilReturn base entry (callSteps args.bytes.size) = some serial := exit
  rw [returned] at e
  obtain rfl := Option.some.inj e
  have start : (entry.pc - base).toNat ∈ shaStarts := by
    simpa [call.pc] using sha_entry_boundary
  have code (j : Nat) (hj : j < Crypto.RISCV64.image.size) :
      scope.protected (base + BitVec.ofNat 64 j) :=
    held _ (.inl (.inr (caller_region_contains_offset (callerImage base)
      call.imageValid j hj)))
  have foot (a : Access) (ha : a ∈ accessTrace (callCode args.bytes.size) entry) :
      a.Within scope.protected :=
    fun i hi => held _ (call_access_borrow call path a ha i hi)
  obtain ⟨final, result, ran, resultView, resultAgree, system⟩ := run_scheduled_sha path perms
    (call_has_return _) placement.imageWindow call.imageAligned placement.fetchExecutable
    (placement.access_trace call) start env timing code foot tick t agree board view
  have budget := (call_instruction_count args.bytes.size).trans count.symm
  rw [budget] at ran
  exact ⟨final, result, ran, resultView, resultAgree, system⟩

#print axioms sha_relocated
#print axioms execute_hash
#print axioms same_trace
#print axioms schedule
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash
