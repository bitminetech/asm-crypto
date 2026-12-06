import Proofs.KzgChallenge.HashDigest
import Proofs.KzgCellChallenge.HashCall
import Proofs.KzgCellChallenge.RISCVHashEntry
import Proofs.HMACSHA256.RISCV64ShaEntry
import Proofs.HMACSHA256.RISCV64ShaTrace
import Proofs.RISCV64.CallResults

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (ShaResources ShaCode establish_sha_entry shaAddress sha_execution_observations
  sha_instruction_events_public shaInstructionEvents ProgramExecution)
open Crypto.Kzg.Challenge (digest_matches)
open Crypto.Kzg.FrFromDigest (digestAt)

-- The reused segment interprets SHA at its exact reached address.
def hashSegment (image : Image) (base : Addr) : Addr :=
  shaBase image base - BitVec.ofInt 64 Crypto.HMACSHA256.RISCV64.sha256Offset

theorem sha_relocated (image : Image) (base : Addr) :
    shaAddress (hashSegment image base) = shaBase image base := by
  unfold shaAddress hashSegment
  rw [BitVec.sub_add_cancel]

structure HashCall (base : Addr) (s out : CPU) (args : Inputs) : Prop where
  result : digestAt out.mem (s.reg 11#5) = (Crypto.Reference.sha256 args.sha).2
  returned : out.pc = s.reg 1#5
  status : out.reg 10#5 = 0
  stack : out.reg 2#5 = s.reg 2#5
  saved : savedRegisters out = savedRegisters s
  untouched : ∀ r ∈ untouchedABIRegs, out.reg r = s.reg r
  frame : ∀ p, ¬(callerStack s).Contains p → ¬(callerOutput s).Contains p → out.mem.cells p = s.mem.cells p

set_option maxHeartbeats 2000000 in
theorem execute_hash (image : Image) (base : Addr) (s : CPU) (args : Inputs)
    (pc : s.pc = shaBase image base) (returnAligned : (s.reg 1).toNat % 2 = 0)
    (length : args.sha.bytes.size < 2 ^ 61)
    (encoding : TranscriptOutput s.mem (s.reg 10) args)
    (rights : ShaResources (shaBase image base) s (args.input 0).bytes) (code : ShaCode (shaBase image base) s.mem) :
    ∃ out events, ProgramExecution (hashSegment image base) s events out ∧
      events.length = callSteps args.sha.bytes.size ∧ HashCall base s out args ∧
      CallerEntry (shaBase image base) s args.sha (args.input 0).bytes ∧
      runUntilReturn (shaBase image base) s (callSteps args.sha.bytes.size) = some out ∧
      events = shaInstructionEvents (callCode args.sha.bytes.size) s := by
  have entry := hash_entry args (shaBase image base) s pc returnAligned length encoding rights code
  have placed : CallerEntry (shaAddress (hashSegment image base)) s args.sha (args.input 0).bytes := by
    rw [sha_relocated]
    exact entry
  obtain ⟨out, returned, fetched, count⟩ := sha_execution_observations (hashSegment image base) s _ _ placed
  obtain ⟨actual, actualRet, link, status, stack, saves, bytes, frame⟩ :=
    caller_sha256 (shaBase image base) s _ _ entry
  rw [sha_relocated, actualRet] at returned
  have eq : out = actual := Option.some.inj returned.symm
  subst out
  obtain ⟨same, sameRun, data, _⟩ := caller_result (shaBase image base) s _ _ entry
  rw [actualRet] at sameRun
  have sameCPU : actual = same := Option.some.inj sameRun
  exact ⟨actual, _, fetched, count, ⟨digest_matches _ _ _ bytes, link, status, stack, saves,
    sameCPU ▸ data.untouched, frame⟩, entry, actualRet, rfl⟩

end Crypto.Kzg.CellChallenge.RISCV64
