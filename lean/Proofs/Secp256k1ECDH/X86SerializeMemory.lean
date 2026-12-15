import Proofs.Secp256k1ECDH.X86SerializeCoordinate
import Proofs.Secp256k1PublicKey.OutputWord

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey.ARM64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.P256.PointLoad.X86_64 (limbs)

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

private theorem bswap64 (v : Val) : Value.bswap .q v = Arm64.rev64 v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Value.bswap, Value.byteRev, Value.trunc_q, Size.bytes, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Arm64.rev64]
  interval_cases i <;> simp (config := {decide := true}) [BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  all_goals
    simp only [← BitVec.getLsbD_eq_getElem]
    repeat' first | rw [BitVec.getLsbD_append] | rw [BitVec.getLsbD_extractLsb']
    simp (config := {decide := true})

/-- Serializer coordinate stores agree with the shared big-endian word writer. -/
theorem coordinate_memory_view (s : Cpu) (off : Nat) :
    byteView (coordinateMemory s off) =
      writeWords (byteView s.mem) (s.regs.get .rbp + BitVec.ofNat 64 off)
        (Crypto.Secp256k1.PublicKey.ARM64.outputWord (limbs s)) 4 := by
  simp (config := {decide := true}) [coordinateMemory, writeWords, byteView_write64, bswap64,
    Crypto.Secp256k1.PublicKey.ARM64.outputWord, limbs, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.Secp256k1.ECDH.X86_64
