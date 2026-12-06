import Proofs.KzgChallenge.RISCVDomain
import Proofs.KzgChallenge.RISCVReady

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (Addr CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op DataGrants observations)
open Crypto.HMACSHA256.RISCV64 (write_of_grant read_of_grant)

def dataEvents (ops : List Op) (s : CPU) : List Access :=
  (observations ops s).flatten.filter Access.isData

theorem data_ready (ops : List Op) (s : CPU)
    (allowed : ∀ a ∈ dataEvents ops s, a.permitted s.mem = true) :
    DataGrants ops s := by
  apply data_grants
  intro event here a there data
  exact allowed a (List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨event, here, there⟩, data⟩)

set_option maxHeartbeats 2500000 in
theorem metadata_events (s : CPU) :
    dataEvents metadataCode s =
      [ .write (s.reg 20#5) .double, .write (s.reg 20#5 + 8#64) .double,
        .write (s.reg 20#5 + 16#64) .double ] := by
  simp (config := {decide := true}) [dataEvents, metadataCode, scalar, liftInstruction,
    observations, Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Access.isData]

set_option maxHeartbeats 4000000 in
theorem domain_events (base : Addr) (s : CPU) (pc : s.pc = base + 66#64) :
    dataEvents domainCode s =
      [ .read (domainStart base) .double, .write (s.reg 20#5 + 24#64) .double,
        .read (domainStart base + 8#64) .double, .write (s.reg 20#5 + 32#64) .double,
        .write (s.reg 20#5 + 40#64) .double, .write (s.reg 20#5 + 48#64) .double ] := by
  have pool : s.pc + 0x3000#64 + 0x4ee#64 = domainStart base := by rw [pc, domain_address]
  simp (config := {decide := true}) [dataEvents, domainCode, scalar, liftInstruction,
    observations, Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Access.isData, pool]

theorem metadata_grants (s : CPU) (aligned : (s.reg 20#5).toNat % 8 = 0)
    (write : s.mem.canWrite (s.reg 20#5) 56 = true) : DataGrants metadataCode s := by
  apply data_ready
  rw [metadata_events]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  have start := write_of_grant aligned (off := 0) (by decide) (by decide) write
  rcases hi with rfl | rfl | rfl
  · simpa using start
  · exact write_of_grant aligned (off := 8) (by decide) (by decide) write
  · exact write_of_grant aligned (off := 16) (by decide) (by decide) write

theorem domain_grants (base : Addr) (s : CPU) (pc : s.pc = base + 66#64)
    (aligned : (s.reg 20#5).toNat % 8 = 0) (write : s.mem.canWrite (s.reg 20#5) 56 = true)
    (pool : (domainStart base).toNat % 8 = 0) (read : s.mem.canRead (domainStart base) 16 = true) :
    DataGrants domainCode s := by
  apply data_ready
  rw [domain_events base s pc]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  have start := read_of_grant pool (off := 0) (by decide) (by decide) read
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using start
  · exact write_of_grant aligned (off := 24) (by decide) (by decide) write
  · exact read_of_grant pool (off := 8) (by decide) (by decide) read
  · exact write_of_grant aligned (off := 32) (by decide) (by decide) write
  · exact write_of_grant aligned (off := 40) (by decide) (by decide) write
  · exact write_of_grant aligned (off := 48) (by decide) (by decide) write

end Crypto.Kzg.Challenge.RISCV64
