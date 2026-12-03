import Proofs.ChaCha20.RISCV64BlockReplay
import Proofs.RISCV64.SailChunkRun

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (DecodedBytes instructionAt)

theorem sail_fetch_member (op : Op) (s : CPU) :
    Access.fetch s.pc op.width ∈ op.accesses s := by
  cases op with
  | addImmediateWord => simp [Op.accesses]
  | core inner =>
    cases inner <;> simp [Op.accesses, Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.width]

theorem sail_block_site {off : Nat} {op : Op}
    (parsed : decodeAt off = some op) :
    Nonempty (DecodedBytes decodeChunk Op.width blockInstructions 0 off op) := by
  unfold decodeAt instructionAt at parsed
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, op) :=
    Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  unfold blockCode at scanned
  exact Crypto.Keccak256.decodedBytes scanned present

end Crypto.ChaCha20.RISCV64
