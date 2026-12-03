import Proofs.Poly1305.RISCV64InitPath
import Proofs.RISCV64.SailChunkRun

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (DecodedBytes instructionAt)

theorem sail_head_fetch (op : Op) (s : CPU) :
    Access.fetch s.pc op.width ∈ op.accesses s := by
  cases op with
  | mul | sltu => simp [Op.accesses]
  | core work =>
    cases work with
    | addImmediateWord => simp [Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Op.width]
    | core inner =>
      cases inner <;> simp [Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Op.width,
        Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses,
        Crypto.HMACSHA256.RISCV64.Op.width]

theorem sail_parsed_site {bytes : List (Array UInt8)} {off : Nat} {op : Op}
    (parsed : decodeAt bytes off = some op) :
    Nonempty (DecodedBytes decodeChunk Op.width bytes 0 off op) := by
  unfold decodeAt instructionAt at parsed
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, op) :=
    Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  exact Crypto.Keccak256.decodedBytes scanned present

end Crypto.Poly1305.RISCV64
