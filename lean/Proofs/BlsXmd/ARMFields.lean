import Proofs.BlsXmd.ARMBytes
import Proofs.BlsXmd.ARMStores
import Proofs.BlsXmd.ARMPadding

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.HMACSHA256.ARM64 (writeWords_word)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)

variable {m : Memory} {p : Address} {a : ByteArray} {s : CPU}

theorem single_byte (m : Memory) (p : Address) (v : UInt8) :
    Holds (m.write8 p v.toBitVec) p (ByteArray.mk #[v]) := by
  intro i
  have hi : i.val < 1 := i.isLt
  have eq : i = ⟨0,by change 0 < 1;decide⟩ := Fin.ext (by change i.val = 0;omega)
  subst i
  rw [read8_write8,if_pos (by simp [addr])]
  rfl

theorem append_byte (data : Holds m p a) (small : a.size < 2^64) (v : UInt8) :
    Holds (m.write8 (addr p a.size) v.toBitVec) p (a ++ ByteArray.mk #[v]) :=
  ((Writes.byte _ _ _).before data (Nat.le_refl _) (by omega)).append (single_byte _ _ _)

theorem trunc_nat (i : Nat) : (BitVec.ofNat 64 i).truncate 8 = (UInt8.ofNat i).toBitVec := by
  simp [UInt8.toBitVec_ofNat']

theorem read_word (m : Memory) (p n : Address) : (m.write64 p n).read64 p = n := by
  simpa [writeWords] using writeWords_word m p (fun _ => n) 1 0 (by decide) (by decide)

theorem seal_data (d : ByteArray)
    (data : Holds s.mem (s.readReg64 .x22+64) (tag d))
    (size : s.readReg64 .x25 = BitVec.ofNat 64 (tag d).size) :
    Holds (sealState s).mem (s.readReg64 .x22+64) (tagged d) ∧
    (sealState s).mem.read64 (s.readReg64 .x22+328) = BitVec.ofNat 64 (tagged d).size := by
  let p := s.readReg64 .x22+64
  have small := tag_length d
  have data' : Holds (s.mem.write8 (p+s.readReg64 .x25) ((s.readReg64 .x25).truncate 8))
      p (tagged d) := by
    rw [size,trunc_nat,suffix_bytes]
    exact append_byte data (by omega) _
  have dst : s.readReg64 .x22+328 = addr p 264 := by
    unfold p addr
    rw [BitVec.add_assoc]
    rfl
  have valid := suffix_size d
  have mem : (sealState s).mem =
      (s.mem.write8 (p+s.readReg64 .x25) ((s.readReg64 .x25).truncate 8)).write64
        (s.readReg64 .x22+328) (s.readReg64 .x25+1) := rfl
  rw [mem,dst]
  refine ⟨(Writes.word _ _ _).before data' (by omega) (by decide),?_⟩
  rw [read_word,size,suffix_bytes,ByteArray.size_append,BitVec.ofNat_add]
  rfl

theorem index_data (i : Nat) (size : a.size = 32)
    (data : Holds s.mem (s.readReg64 .x26) a)
    (index : s.readReg64 .x27 = BitVec.ofNat 64 (i+1)) :
    Holds (indexState s).mem (s.readReg64 .x26) (a ++ i2osp (i+1) 1) := by
  have mem : (indexState s).mem =
      s.mem.write8 (s.readReg64 .x26+32) ((s.readReg64 .x27).truncate 8) := rfl
  have p : s.readReg64 .x26+32 = addr (s.readReg64 .x26) a.size := by rw [size];rfl
  rw [mem,index,trunc_nat,counter_encoding,p]
  exact append_byte data (by omega) _

theorem pad_data (s : CPU) :
    Holds (padState s).mem (s.readReg64 .x26) (ByteArray.mk (Array.replicate 64 0)) := by
  intro i
  have hi : i.val < 64 := i.isLt
  let k : Fin 8 := ⟨i.val % 8,by omega⟩
  have eq : 8*(i.val/8)+k.val = i.val := by dsimp [k];omega
  have z := writeWords_byte s.mem (s.readReg64 .x26) (fun _ => 0#64)
    8 (i.val/8) k (by omega) (by decide)
  rw [BitVec.add_assoc,← BitVec.ofNat_add,eq] at z
  change (writeWords s.mem (s.readReg64 .x26) (fun _ => 0#64) 8).read8
    (addr (s.readReg64 .x26) i.val) = ((Array.replicate 64 (0 : UInt8))[i.val]).toBitVec
  simp [addr,z]

#print axioms single_byte
#print axioms append_byte
#print axioms trunc_nat
#print axioms read_word
#print axioms seal_data
#print axioms index_data
#print axioms pad_data

end Crypto.BlsXmd.ARM64
