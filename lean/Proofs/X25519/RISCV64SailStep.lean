import Proofs.X25519.RISCV64SailDecode
import Proofs.X25519Invert.RISCV64SailRetire
import Proofs.RISCV64.SailChunkRun
import Proofs.RISCV64.SailOpSchedule

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (DecodedBytes CodeLoaded)
open Crypto.X25519.Invert.RISCV64 (Op valid instruction operands_retire)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem image_operands_checked : (instructions.all fun chunk => (decodeChunk chunk).any valid) = true := by
  decide +kernel

theorem site_valid {off : Nat} {op : Op} (site : DecodedBytes decodeChunk Op.width instructions 0 off op) :
    valid op = true := by
  have member := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have checked := List.all_eq_true.mp image_operands_checked site.bytes member
  simpa only [site.decoded, Option.any_some] using checked

theorem parsed_site {off : Nat} {op : Op} (parsed : decodeAt off = some op) :
    Nonempty (DecodedBytes decodeChunk Op.width instructions 0 off op) := by
  unfold decodeAt Crypto.Keccak256.instructionAt at parsed
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, op) :=
    Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  exact Crypto.Keccak256.decodedBytes scanned present

/-- Sail fetches and retires an exact instruction from the top-level image.
The caller supplies the architectural RAM and operand grants for the site. -/
theorem linked_sail_step {base : Addr} {s : CPU} {m : Machine} {off : Nat} {op : Op}
    (site : DecodedBytes decodeChunk Op.width instructions 0 off op)
    (pc : s.pc = base + BitVec.ofNat 64 off) (aligned : s.pc.toNat % 2 = 0)
    (code : CodeLoaded (fun address => UInt8.ofBitVec (s.mem.read8 address)) base instructions)
    (placed : ChunkCodePlacement instructions base s.mem)
    (board : ScalarBoard m) (view : StateAgrees m s) (grants : OperandMemory s (op.accesses s)) :
    ∃ next ast, decodeFetched m (instructionBits s.mem s.pc) = some (op.width, .ok ast m) ∧
      instruction (op.width, ast) = some op ∧ stepScalar.run m = .ok (some ast) next ∧
      StateAgrees next (op.step s) ∧ SystemRegistersAgree m next := by
  obtain ⟨packed, fetchPlace⟩ := placed.site_fetch site pc aligned
  have live := DecodedBytes.live_chunk site code
  have cert := x25519LadderDecode m site.before.length board.decode live.1
  obtain ⟨ast, decoded, projected⟩ := certified_packed_chunk_fetched site code pc packed cert
  obtain ⟨next, retired, relation, system⟩ :=
    operands_retire board view aligned (site_valid site) grants projected
  have step := stepScalar_of_fetch (board.fetch view.regs.pc view.ram fetchPlace) decoded board.compressed retired
  exact ⟨next, ast, decoded, projected, step, relation, system⟩

end Crypto.X25519.Ladder.RISCV64
