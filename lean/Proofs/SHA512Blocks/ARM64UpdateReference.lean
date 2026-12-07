import Proofs.SHA512Blocks.ARM64UpdateAdmission
import Proofs.SHA512Blocks.MessageBlocks

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word compress initial)
open Crypto.Reference.SHA512Blocks (compressBlocks readBlocks)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.SHA512Block.ARM64 (hashAddress inputHash)

set_option maxRecDepth 8192 in
theorem fullUpdate_reference {base : Word} (s : Arm64.State) (message : Array UInt8)
    (pc : s.pc = base + 156#64) (live : s.status = .Running) (aligned : s.spAligned = true)
    (write : s.mem.canWrite (s.sp + 96#64) 8 = true)
    (size : (s.readReg64 .x2).toNat = message.size / 128)
    (rights : FullBorrow base s)
    (data : ∀ i : Fin (128 * (s.readReg64 .x2).toNat),
      (countStored s).read8 ((fullAddresses s).data + BitVec.ofNat 64 i.val) = message[i.val]!.toBitVec)
    (iv : inputHash (fullEntry s) = initial) :
    let back := returned (fullEntry s) (s.readReg64 .x2).toNat
    ∀ i : Fin 8, back.mem.read64 ((fullAddresses s).hash + BitVec.ofNat 64 (8 * i.val)) =
      ((messageBlocks message).foldl (fun h block => compress block h) initial).words.get i := by
  dsimp only
  let start := fullEntry s
  let count := s.readReg64 .x2
  let args := snapshot start count
  have admitted := rights.admits pc live aligned write
  have view := direct_effect s pc aligned write
  have dataAddress : (addresses start).data = (fullAddresses s).data := view.data
  have dataBytes : ∀ i : Nat, i < args.data.toArray.size → args.data.toArray[i]! = message[i]! := by
    intro i bound
    have inside : i < 128 * count.toNat := by simpa only [args, Vector.size_toArray] using bound
    rw [getElem!_pos args.data.toArray i bound]
    apply UInt8.toBitVec_inj.mp
    have equal := snapshot_data start count ⟨i, inside⟩
    have encoded : (args.data.toArray[i]).toBitVec = args.data[i].toBitVec := rfl
    exact encoded.trans (equal.trans (by rw [dataAddress, show start.mem = countStored s from view.memory]; exact data ⟨i, inside⟩))
  have blocks : argumentBlocks args = messageBlocks message := by
    change readBlocks args.data.toArray count.toNat = _
    rw [size]
    apply readBlocks_prefix
    · rw [Vector.size_toArray]
      change 128 * (s.readReg64 .x2).toNat = _
      rw [size]
    · exact dataBytes
  intro i
  have result := admitted.result.hash i
  have target : hashAddress start = (fullAddresses s).hash := view.context
  change (returned start count.toNat).mem.read64 (hashAddress start + _) =
    (compressBlocks (inputHash start) (argumentBlocks args)).words.get i at result
  rw [target, iv, blocks] at result
  exact result

end Crypto.SHA512Blocks.ARM64.Caller
