import Proofs.KzgCellChallenge.WorkspaceEncoding
import Proofs.HMACSHA256.ARM64ShaEntry
import Proofs.HMACSHA256.ARM64NativeExecution
import Proofs.HMACSHA256.RISCV64ShaEntry
import Proofs.RISCV64.SailCall
import Proofs.HMACSHA256.X86ShaEntry

namespace Crypto.Kzg.CellChallenge

open Crypto.HMACSHA256 (EncodedByteList)

theorem Inputs.sha_layout (args : Inputs) : args.sha.WellFormed :=
  message_fits args.commitments args.entries

theorem Inputs.extent_lt (args : Inputs) (small : args.sha.bytes.size < 2 ^ 61) :
    (args.input 0).bytes < 2 ^ 64 := by
  have count := message_size args.commitments args.entries
  change (message args.commitments args.entries).bytes.size < 2 ^ 61 at small
  rw [count] at small
  change 72 + 48 * args.commitments.size + 2112 * args.entries.size < 2 ^ 64
  omega

namespace ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256.ARM64 (ShaResources ShaCallResult establish_sha_entry sha_actual_call)

theorem hash_body (args : Inputs) (base : BitVec 64) (s : State)
    (pc : s.pc = base) (live : s.status = .Running) (length : args.sha.bytes.size < 2 ^ 61)
    (work : TranscriptOutput s.mem (s.readReg64 .x0) args)
    (resources : ShaResources base s (args.input 0).bytes) :
    ∃ out trace, ShaCallResult base s out args.sha trace := by
  apply sha_actual_call
  exact establish_sha_entry args.sha_layout (Nat.le_refl _) (args.extent_lt length) length
    work.encoded resources pc live

end ARM64

namespace X86_64

open X86
open Crypto.X86_64 (Event NativeSerial byteView sha256_native_serial)
open Crypto.HMACSHA256.X86_64 (ShaResources establish_sha_entry)

theorem hash_body (args : Inputs) (base : Val) (s : Cpu) {authority : Crypto.Baseline.Authority}
    (pc : s.rip = base) (live : s.ms = none) (length : args.sha.bytes.size < 2 ^ 61)
    (work : TranscriptOutput (byteView s.mem) (s.regs.get .rdi) args)
    (resources : ShaResources base s args.sha (args.input 0).bytes authority)
    (returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    ∃ out events, NativeSerial base s out args.sha (args.input 0).bytes authority events := by
  obtain ⟨out, run⟩ := sha256_native_serial (establish_sha_entry args.sha_layout (Nat.le_refl _)
    (args.extent_lt length) length work.encoded resources pc live returnCanonical)
  exact ⟨out, _, run⟩

end X86_64

namespace RISCV64

open Crypto.RISCV64 (Addr CPU CallerEntry)
open Crypto.HMACSHA256.RISCV64 (ShaCode ShaResources establish_sha_entry)

theorem hash_entry (args : Inputs) (base : Addr) (s : CPU)
    (pc : s.pc = base) (link : (s.reg 1).toNat % 2 = 0) (length : args.sha.bytes.size < 2 ^ 61)
    (work : TranscriptOutput s.mem (s.reg 10) args)
    (resources : ShaResources base s (args.input 0).bytes) (code : ShaCode base s.mem) :
    CallerEntry base s args.sha (args.input 0).bytes :=
  establish_sha_entry args.sha_layout (Nat.le_refl _) (args.extent_lt length) length
    work.encoded resources code pc link

end RISCV64

end Crypto.Kzg.CellChallenge
