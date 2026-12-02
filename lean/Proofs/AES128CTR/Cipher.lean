import Proofs.AES128CTR.Mix
import Proofs.AES128CTR.Transpose

namespace Crypto.AES128CTR

open Crypto.Reference (AES128Schedule)
open EthLib.Cryptography.Aes (Block cipher round roundKey middleRounds)

def blockInWords (words : Words) (block : Fin 4) : Block :=
  Vector.ofFn fun i =>
    let lane := 16 * block.val + i.val
    let group : Fin 8 := ⟨lane / 8, by have := block.isLt; have := i.isLt; omega⟩
    UInt8.ofBitVec ((words group).extractLsb' (8 * (lane % 8)) 8)

theorem blockInPlanes_bitslice (words : Words) (block : Fin 4) :
    blockInPlanes (bitslice words) block = blockInWords words block := by
  apply Vector.ext
  intro i hi
  simp only [blockInPlanes, blockInWords, Vector.getElem_ofFn]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let lane := 16 * block.val + i
  let group : Fin 8 := ⟨lane / 8, by have := block.isLt; dsimp only [lane]; omega⟩
  let byte : Fin 8 := ⟨lane % 8, Nat.mod_lt _ (by decide)⟩
  let plane : Fin 8 := ⟨j, hj⟩
  have laneIndex : 8 * group.val + byte.val = lane := by
    dsimp only [group, byte]
    omega
  have bit := congrArg (fun w : BitVec 1 => w.getLsbD 0)
    (congrFun (bytePlanes_laneByte (atLane (bitslice words) lane)) plane)
  change (BitVec.ofBool ((laneByte (atLane (bitslice words) lane)).toBitVec.getLsbD j)).getLsbD 0 =
    (BitVec.ofBool ((bitslice words plane).getLsbD lane)).getLsbD 0 at bit
  simp only [BitVec.getLsbD_ofBool, decide_true, Bool.true_and] at bit
  change (laneByte (atLane (bitslice words) lane)).toBitVec.getLsbD j = _
  rw [bit, ← laneIndex, bitslice_at]
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  rfl

theorem bitslice_unbitslice (planes : Words) : bitslice (unbitslice planes) = planes := by
  funext plane
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let group : Fin 8 := ⟨j / 8, by omega⟩
  let byte : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have address : 8 * group.val + byte.val = j := by dsimp only [group, byte]; omega
  rw [← address, bitslice_at, unbitslice_at]

def encryptPlanes (keys : Fin 11 → Planes 64) (input : Planes 64) : Planes 64 :=
  let first := xorPlanes input (keys 0)
  let middle := (middleRounds 10).foldl (fun s r =>
    mixRound (substitute s) (keys ⟨r.val, by omega⟩) true) first
  mixRound (substitute middle) (keys 10) false

def encryptWords (keys : Fin 11 → Planes 64) (input : Words) : Words :=
  unbitslice (encryptPlanes keys (bitslice input))

private theorem cipherRounds (keys : Fin 11 → Planes 64) (schedule : AES128Schedule)
    (block : Fin 4) (represented : ∀ i : Fin 11,
      blockInPlanes (keys i) block = roundKey (Nr := 10) schedule i.val (by omega))
    (rounds : List {r : Nat // r ≤ 10}) (input : Planes 64) :
    blockInPlanes (rounds.foldl (fun s r => mixRound (substitute s) (keys ⟨r.val, by omega⟩) true) input)
      block =
      rounds.foldl (fun s r => round s (roundKey (Nr := 10) schedule r.val r.property))
        (blockInPlanes input block) := by
  induction rounds generalizing input with
  | nil => rfl
  | cons r rest ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    simp only [blockInPlanes_mixRound, blockInPlanes_substitute, represented, if_true, round]

theorem encryptWords_block (keys : Fin 11 → Planes 64) (schedule : AES128Schedule)
    (input : Words) (block : Fin 4) (represented : ∀ i : Fin 11,
      blockInPlanes (keys i) block = roundKey (Nr := 10) schedule i.val (by omega)) :
    blockInWords (encryptWords keys input) block = cipher 10 schedule (blockInWords input block) := by
  rw [← blockInPlanes_bitslice (encryptWords keys input), encryptWords, bitslice_unbitslice]
  simp only [encryptPlanes, cipher, blockInPlanes_mixRound, blockInPlanes_substitute,
    Bool.false_eq_true, if_false, represented, cipherRounds keys schedule block represented, blockInPlanes_xor,
    blockInPlanes_bitslice]
  rfl

end Crypto.AES128CTR
