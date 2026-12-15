import Models.Secp256k1PointDoubleImage
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.RISCV64.Generated.SailSecp256k1PointDoubleDecode
import Proofs.RISCV64.SailOperandProof

namespace Crypto.Secp256k1.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op decodeAt decodeChunk sail_parsed_site)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (CodeLoaded DecodedBytes)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

abbrev image := PointDoubleImage.RISCV64.instructions

private theorem supported_forms :
    image.all (fun bytes => ((decodeChunk bytes).map validPoly).getD false) = true := by
  decide +kernel

/-- Every decoded instruction in the linked parent routine positively retires
    in the pinned Sail model under the scalar board and access assumptions. -/
theorem retire_instruction {base : Addr} {s : CPU} {m : Machine} {off : Nat} {op : Op}
    (decoded : decodeAt image off = some op)
    (position : s.pc = base + BitVec.ofNat 64 off) (aligned : s.pc.toNat % 2 = 0)
    (loaded : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base image)
    (placement : ChunkCodePlacement image base s.mem)
    (permission : OperandMemory s (op.accesses s))
    (platform : ScalarBoard m) (view : StateAgrees m s) :
    ∃ after ast, stepScalar.run m = .ok (some ast) after ∧
      StateAgrees after (op.step s) ∧ SystemRegistersAgree m after := by
  obtain ⟨site⟩ := sail_parsed_site decoded
  have member : site.bytes ∈ image :=
    (congrArg (fun bytes => site.bytes ∈ bytes) site.partition).mpr (by simp)
  have valid := (List.all_eq_true.mp supported_forms) site.bytes member
  rw [site.decoded] at valid
  change validPoly op = true at valid
  obtain ⟨packed, available⟩ := placement.site_fetch site position aligned
  have within := (DecodedBytes.live_chunk site loaded).1
  have covered : site.before.length ∈ checkedSecp256k1PointDoubleStarts := by
    rw [← Option.some.inj secp256k1pointdoubleDecodeStartsComplete, List.mem_range]
    exact within
  have certified := secp256k1pointdoubleDecodeAtStarts m platform.decode site.before.length covered
  obtain ⟨ast, recognized, projection⟩ := certified_packed_chunk_fetched site loaded position packed certified
  obtain ⟨after, retired, out, system⟩ := polyOperand_retire platform view aligned valid permission projection
  have exactStep := stepScalar_of_fetch (platform.fetch view.regs.pc view.ram available)
    recognized platform.compressed retired
  exact ⟨after, ast, exactStep, out, system⟩

/-- A complete decoded parent segment lifts to the pinned Sail interpreter
    under its per-step RAM placement obligations. -/
theorem scheduled_parent_sail {base : Addr} {P : Addr → Prop}
    {env : Crypto.RISCV64.MemorySchedule P} {tick : Nat} {s out : CPU}
    {code : List Op} {events : List (List Crypto.RISCV64.Access)} {m : Machine}
    (path : Crypto.Poly1305.RISCV64.ScheduledExecution image base env tick s code events out)
    (placement : Crypto.Poly1305.RISCV64.SailScheduleFacts image base env tick s code)
    (platform : ScalarBoard m) (view : StateAgrees m s) :
    ∃ after, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m s events after out ∧
      StateAgrees after out ∧ SystemRegistersAgree m after := by
  have valid : (image.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel
  apply path.to_sail placement valid _ platform view
  intro machine n profile fits
  apply secp256k1pointdoubleDecodeAtStarts machine profile n
  rw [← Option.some.inj secp256k1pointdoubleDecodeStartsComplete, List.mem_range]
  exact fits

end Crypto.Secp256k1.PointDouble.RISCV64
