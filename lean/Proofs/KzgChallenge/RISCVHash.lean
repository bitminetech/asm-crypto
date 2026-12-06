import Proofs.KzgChallenge.HashDigest
import Proofs.KzgChallenge.RISCVSetup
import Proofs.HMACSHA256.RISCV64ShaEntry
import Proofs.HMACSHA256.RISCV64ShaTrace
import Proofs.RISCV64.CallResults

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (ShaResources ShaCode establish_sha_entry shaAddress sha_execution_observations
  sha_instruction_events_public shaInstructionEvents ProgramExecution)
open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.FrFromDigest (digestAt)

def hashTarget (image : Image) (base : Addr) : Addr :=
  base + BitVec.ofInt 64 image.linked.shaOffset

-- The reused segment interprets SHA at its exact reached address.
def hashSegment (image : Image) (base : Addr) : Addr :=
  hashTarget image base - BitVec.ofInt 64 Crypto.HMACSHA256.RISCV64.sha256Offset

theorem sha_relocated (image : Image) (base : Addr) :
    shaAddress (hashSegment image base) = hashTarget image base := by
  unfold shaAddress hashSegment
  rw [BitVec.sub_add_cancel]

structure HashCall (base : Addr) (s out : CPU) (blob : Blob) (commitment : Bytes48) : Prop where
  result : digestAt out.mem (s.reg 11#5) = (Crypto.Reference.sha256 (message blob commitment)).2
  returned : out.pc = s.reg 1#5
  status : out.reg 10#5 = 0
  stack : out.reg 2#5 = s.reg 2#5
  saved : savedRegisters out = savedRegisters s
  untouched : ∀ r ∈ untouchedABIRegs, out.reg r = s.reg r
  frame : ∀ p, ¬(callerStack s).Contains p → ¬(callerOutput s).Contains p → out.mem.cells p = s.mem.cells p

set_option maxHeartbeats 2000000 in
theorem execute_hash (image : Image) (base : Addr) (s : CPU) (blob : Blob) (commitment : Bytes48)
    (pc : s.pc = hashTarget image base) (returnAligned : (s.reg 1).toNat % 2 = 0)
    (encoding : EncodedByteList s.mem (s.reg 10) (message blob commitment))
    (rights : ShaResources (hashTarget image base) s 131200) (code : ShaCode (hashTarget image base) s.mem) :
    ∃ out events, ProgramExecution (hashSegment image base) s events out ∧
      events.length = callSteps (message blob commitment).bytes.size ∧ HashCall base s out blob commitment ∧
      CallerEntry (hashTarget image base) s (message blob commitment) 131200 ∧
      runUntilReturn (hashTarget image base) s (callSteps (message blob commitment).bytes.size) = some out ∧
      events = shaInstructionEvents (callCode (message blob commitment).bytes.size) s := by
  have size : (message blob commitment).bytes.size < 2 ^ 61 := by rw [message_size]; decide
  have entry := establish_sha_entry (message_well_formed blob commitment) (by change 131200 ≤ 131200; decide) (by change 131200 < 2 ^ 64; decide)
    size encoding rights code pc returnAligned
  have placed : CallerEntry (shaAddress (hashSegment image base)) s (message blob commitment) 131200 := by
    rw [sha_relocated]
    exact entry
  obtain ⟨out, returned, fetched, count⟩ := sha_execution_observations (hashSegment image base) s _ _ placed
  obtain ⟨actual, actualRet, link, status, stack, saves, bytes, frame⟩ :=
    caller_sha256 (hashTarget image base) s _ _ entry
  rw [sha_relocated, actualRet] at returned
  have eq : out = actual := Option.some.inj returned.symm
  subst out
  obtain ⟨same, sameRun, data, _⟩ := caller_result (hashTarget image base) s _ _ entry
  rw [actualRet] at sameRun
  have sameCPU : actual = same := Option.some.inj sameRun
  exact ⟨actual, _, fetched, count, ⟨digest_matches _ _ _ bytes, link, status, stack, saves,
    sameCPU ▸ data.untouched, frame⟩, entry, actualRet, rfl⟩

end Crypto.Kzg.Challenge.RISCV64
