import Proofs.P256PointLoad.OtherCallEntry
import Proofs.Poly1305.RISCV64SailReplay
import Proofs.RISCV64.Generated.SailP256PointLoadDecode
import Proofs.RISCV64.SailOperandProof

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (CodeLoaded DecodedBytes)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

private def image := PointLoadImage.RISCV64.instructions

private theorem branch_form : ∀ i : Fin 9, validPoly (callInstruction i) = true := by decide +kernel

theorem retire_actual_call (i : Fin 9) {base : Addr} {s : CPU} {m : Machine}
    (position : s.pc = base + BitVec.ofNat 64 (branchOffset i)) (aligned : s.pc.toNat % 2 = 0)
    (loaded : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base image)
    (placement : ChunkCodePlacement image base s.mem)
    (permission : OperandMemory s ((callInstruction i).accesses s))
    (platform : ScalarBoard m) (view : StateAgrees m s) :
    ∃ after ast, stepScalar.run m = .ok (some ast) after ∧
      StateAgrees after ((callInstruction i).step s) ∧ SystemRegistersAgree m after := by
  have decoded : Crypto.Poly1305.RISCV64.decodeAt image (branchOffset i) = some (callInstruction i) := branch_link i
  obtain ⟨site⟩ := Crypto.Poly1305.RISCV64.sail_parsed_site decoded
  obtain ⟨packed, available⟩ := placement.site_fetch site position aligned
  have within := (DecodedBytes.live_chunk site loaded).1
  have covered : site.before.length ∈ checkedP256PointLoadStarts := by
    have all := Option.some.inj p256pointloadDecodeStartsComplete
    rw [← all, List.mem_range]
    exact within
  have certified := p256pointloadDecodeAtStarts m platform.decode site.before.length covered
  obtain ⟨ast, recognized, projection⟩ := certified_packed_chunk_fetched site loaded position packed certified
  obtain ⟨after, retired, out, system⟩ := polyOperand_retire platform view aligned (branch_form i) permission projection
  have exactStep := stepScalar_of_fetch (platform.fetch view.regs.pc view.ram available) recognized platform.compressed retired
  exact ⟨after, ast, exactStep, out, system⟩

end Crypto.P256.PointLoad.RISCV64
