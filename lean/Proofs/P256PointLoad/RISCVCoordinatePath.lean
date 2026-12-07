import Proofs.P256PointLoad.RISCVCoordinateCheck
import Proofs.P256PointLoad.RISCVFramePath
import Proofs.AES128CTR.RISCV64Fragments

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (Op execute scalar DataGrants CodeGrants Replay loaded checkFragment
  fragment_replay dataEvents dataEvents_append dataGrants_append data_grants_of_events)
open Crypto.X25519.Add.RISCV64 (execute_append)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private def byteAt (dst : Reg) (off : Addr) : Op := scalar (.load .byte dst 18 off) 4

private def nextByte (dst : Reg) (off : Addr) : List Op :=
  [scalar (.slli dst dst 8) 2, byteAt 31 off, scalar (.or dst dst 31) 4]

private def byteTail (dst : Reg) (off : Addr) : Nat → List Op
  | 0 => []
  | n + 1 => byteTail dst off n ++ nextByte dst (off + BitVec.ofNat 64 (n + 1))

private def readWord (dst : Reg) (off : Addr) : List Op := byteAt dst off :: byteTail dst off 7

def readCoordinates (off : Nat) : List Op :=
  readWord 17 (BitVec.ofNat 64 off) ++ readWord 16 (BitVec.ofNat 64 (off + 8)) ++
    readWord 15 (BitVec.ofNat 64 (off + 16)) ++ readWord 14 (BitVec.ofNat 64 (off + 24))

private theorem aes_tail (dst : Reg) (off : Addr) (n : Nat) :
    (byteTail dst off n).map Crypto.AES128CTR.RISCV64.Op.core =
      AES128GHASH.RV64.loadSuffix dst 18 31 off n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [byteTail, List.map_append, ih, AES128GHASH.RV64.loadSuffix]
    rfl

private theorem aes_word (dst : Reg) (off : Addr) :
    (readWord dst off).map Crypto.AES128CTR.RISCV64.Op.core = AES128GHASH.RV64.loadBE dst 18 31 off := by
  simp only [readWord, List.map_cons, aes_tail]
  rfl

theorem aes_coordinates (off : Nat) :
    (readCoordinates off).map Crypto.AES128CTR.RISCV64.Op.core = loadCoordinate off := by
  simp only [readCoordinates, loadCoordinate, List.map_append, aes_word]

def rejectOffset (second : Bool) : Addr := if second then 0xd8 else 0x252
def inputOffset (second : Bool) : Nat := if second then 33 else 1
def checkOffset (second : Bool) : Nat := if second then 430 else 52

def coordinatePath (second : Bool) : List Op :=
  readCoordinates (inputOffset second) ++ (compareModulus ++ [errorStatus, reject (rejectOffset second)])

theorem coordinate_checked (second : Bool) : checkFragment frameImage (checkOffset second) (coordinatePath second) = true := by
  cases second <;> decide +kernel

theorem coordinate_path_effect (second : Bool) (s : CPU) :
    CheckedCoordinate (inputOffset second) (rejectOffset second) s (execute (coordinatePath second) s) := by
  have lowered := Crypto.AES128CTR.RISCV64.run_core (readCoordinates (inputOffset second)) s
  rw [aes_coordinates] at lowered
  rw [coordinatePath, execute_append, ← lowered]
  exact check_coordinate_effect _ _ s

private theorem byte_step (dst : Reg) (off : Addr) (s : CPU) (distinct : dst ≠ 18#5) :
    ((byteAt dst off).step s).reg 18 = s.reg 18 := by
  change ((s.advance 4).put dst ((s.mem.read8 (s.reg 18 + off)).zeroExtend 64)).reg 18 = _
  simp [Crypto.RISCV64.reg_put, Ne.symm distinct]

private theorem next_observation (dst : Reg) (off : Addr) (s : CPU) (distinct : dst ≠ 18#5) :
    dataEvents (nextByte dst off) s = [Access.read (s.reg 18 + off) .byte] ∧
      (execute (nextByte dst off) s).reg 18 = s.reg 18 := by
  let shifted := (s.advance 2).put dst (s.reg dst <<< 8)
  have keeps : shifted.reg 18 = s.reg 18 := by
    simp [shifted, Crypto.RISCV64.reg_put, Ne.symm distinct]
  let read := (byteAt 31 off).step shifted
  have afterRead : read.reg 18 = s.reg 18 := (byte_step 31 off shifted (by decide)).trans keeps
  have target : (18 : Reg) ≠ dst := Ne.symm distinct
  constructor
  · change [Access.read (shifted.reg 18 + off) .byte] = _
    rw [keeps]
  · change ((read.advance 4).put dst (read.reg dst ||| read.reg 31)).reg 18 = _
    simpa only [Crypto.RISCV64.reg_put, if_neg (show 18#5 ≠ 0#5 by decide), if_neg target,
      Crypto.RISCV64.reg_advance] using afterRead

private theorem tail_observations (dst : Reg) (off : Addr) (count : Nat) (s : CPU) (distinct : dst ≠ 18#5) :
    dataEvents (byteTail dst off count) s =
      (List.range count).map (fun j => Access.read (s.reg 18 + (off + BitVec.ofNat 64 (j + 1))) .byte) ∧
      (execute (byteTail dst off count) s).reg 18 = s.reg 18 := by
  induction count generalizing s with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨prior, kept⟩ := ih s
    obtain ⟨seen, unchanged⟩ := next_observation dst (off + BitVec.ofNat 64 (n + 1)) (execute (byteTail dst off n) s) distinct
    rw [byteTail, dataEvents_append, execute_append, prior, seen, kept, List.range_succ, List.map_append]
    exact ⟨rfl, unchanged.trans kept⟩

attribute [local irreducible] byteTail

private theorem word_observations (dst : Reg) (off : Addr) (s : CPU) (distinct : dst ≠ 18#5) :
    dataEvents (readWord dst off) s =
      Access.read (s.reg 18 + off) .byte ::
        (List.range 7).map (fun j => Access.read (s.reg 18 + (off + BitVec.ofNat 64 (j + 1))) .byte) ∧
      (execute (readWord dst off) s).reg 18 = s.reg 18 := by
  let read := (byteAt dst off).step s
  have keeps := byte_step dst off s distinct
  obtain ⟨reads, after⟩ := tail_observations dst off 7 read distinct
  have first : ((byteAt dst off).accesses s).drop 1 = [Access.read (s.reg 18 + off) .byte] := rfl
  have observed : dataEvents (readWord dst off) s =
      [Access.read (s.reg 18 + off) .byte] ++ dataEvents (byteTail dst off 7) read := by
    simp only [readWord, dataEvents, first, read]
  have actual : (execute (readWord dst off) s).reg 18 = (execute (byteTail dst off 7) read).reg 18 := rfl
  constructor
  · rw [observed, reads, keeps]
    rfl
  · exact actual.trans (after.trans keeps)

def coordinateReads (p : Addr) (off : Nat) : List Access :=
  [off, off + 8, off + 16, off + 24].flatMap (fun start =>
    Access.read (p + BitVec.ofNat 64 start) .byte ::
      (List.range 7).map (fun j => Access.read (p + (BitVec.ofNat 64 start + BitVec.ofNat 64 (j + 1))) .byte))

attribute [local irreducible] readWord

theorem coordinate_observations (off : Nat) (s : CPU) :
    dataEvents (readCoordinates off) s = coordinateReads (s.reg 18) off := by
  let a := execute (readWord 17 (BitVec.ofNat 64 off)) s
  let b := execute (readWord 16 (BitVec.ofNat 64 (off + 8))) a
  let c := execute (readWord 15 (BitVec.ofNat 64 (off + 16))) b
  have ra := word_observations 17 (BitVec.ofNat 64 off) s (by decide)
  have rb := word_observations 16 (BitVec.ofNat 64 (off + 8)) a (by decide)
  have rc := word_observations 15 (BitVec.ofNat 64 (off + 16)) b (by decide)
  have rd := word_observations 14 (BitVec.ofNat 64 (off + 24)) c (by decide)
  simp only [readCoordinates, dataEvents_append, execute_append]
  change dataEvents (readWord 17 (BitVec.ofNat 64 off)) s ++
    dataEvents (readWord 16 (BitVec.ofNat 64 (off + 8))) a ++
    dataEvents (readWord 15 (BitVec.ofNat 64 (off + 16))) b ++
    dataEvents (readWord 14 (BitVec.ofNat 64 (off + 24))) c = _
  rw [ra.1, rb.1, rc.1, rd.1, rc.2, rb.2, ra.2]
  simp only [coordinateReads, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

end Crypto.P256.PointLoad.RISCV64
