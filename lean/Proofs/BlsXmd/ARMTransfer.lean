import Proofs.BlsXmd.ARMFields
import Proofs.BlsXmd.ARMPrefix

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

def transfer (m : Memory) (src dst : Address) (n : Nat) :=
  writeWords m dst (fun i => m.read64 (addr src (8*i))) n

variable {m : Memory} {p q : Address} {a : ByteArray} {n : Nat}

theorem transfer_frame (m : Memory) (p q : Address) (n : Nat) :
    Writes m (transfer m p q n) q (8*n) := Writes.words _ _ _ _

theorem transfer_read (m : Memory) (p q : Address) (n : Nat) (small : 8*n < 2^64)
    (i : Nat) (hi : i < 8*n) : (transfer m p q n).read8 (addr q i) = m.read8 (addr p i) := by
  let k : Fin 8 := ⟨i%8,by omega⟩
  have pos : 8*(i/8)+k.val = i := by dsimp [k];omega
  have w := writeWords_byte m q (fun j => m.read64 (addr p (8*j))) n (i/8) k (by omega) small
  rw [read64_byte] at w
  change (transfer m p q n).read8 (addr (addr q (8*(i/8))) k.val) =
    m.read8 (addr (addr p (8*(i/8))) k.val) at w
  rwa [addr_add,addr_add,pos] at w

theorem transfer_data (data : Holds m p a) (q : Address) (n : Nat) (size : a.size = 8*n)
    (small : 8*n < 2^64) : Holds (transfer m p q n) q a := by
  intro i
  rw [transfer_read m p q n small i.val (by rw [← size];exact i.isLt)]
  exact data i

theorem second_read (m : Memory) (p : Address) (i : Nat) (bound : i+8 ≤ 32) :
    (transfer m p (p+360) 2).read64 (addr p i) = m.read64 (addr p i) := by
  apply read64_eq_of_cells
  intro j
  apply (transfer_frame m p (p+360) 2).cells
  intro k hk
  change addr (addr p i) j.val ≠ addr (addr p 360) k
  rw [addr_add,addr_add]
  exact addr_ne _ (by omega) (by omega)

theorem pair_words (m : Memory) (p q : Address) :
    (m.write64 q (m.read64 p)).write64 (q+8) (m.read64 (p+8)) = transfer m p q 2 := by
  simp [transfer,writeWords,addr]

theorem begin_memory (s : CPU) :
    (beginBlockState s).mem = transfer s.mem (s.readReg64 .x22) (s.readReg64 .x22+360) 4 := by
  have a := second_read s.mem (s.readReg64 .x22) 16 (by decide)
  have b := second_read s.mem (s.readReg64 .x22) 24 (by decide)
  simp only [addr,show BitVec.ofNat 64 16 = 16 by rfl,show BitVec.ofNat 64 24 = 24 by rfl] at a b
  simp only [beginBlockState,Arm64.State.setMem,Arm64.State.setPC]
  rw [pair_words,a,b]
  simp [transfer,writeWords,addr]

theorem first_data (s : CPU) (data : Holds s.mem (s.readReg64 .x22) a) (size : a.size = 32) :
    Holds (beginBlockState s).mem (s.readReg64 .x22+360) a := by
  rw [begin_memory]
  exact transfer_data data _ 4 size (by decide)

theorem prefix_memory (s : CPU) :
    let src := s.pc + 39348
    let dst := s.readReg64 .x26
    let mid := transfer s.mem src dst 2
    (prefixState s).mem = mid.write8 (dst+16) (mid.read8 (src+16)) := by
  dsimp only
  rw [← pair_words]
  rfl

theorem prefix_data (s : CPU) (data : Holds s.mem (s.pc+39348) oversizeDstPrefix)
    (apart : ∀ j < 16, s.pc+39348+16 ≠ addr (s.readReg64 .x26) j) :
    Holds (prefixState s).mem (s.readReg64 .x26) oversizeDstPrefix := by
  let p := s.pc+39348
  let q := s.readReg64 .x26
  have last : (transfer s.mem p q 2).read8 (p+16) = s.mem.read8 (p+16) := by
    unfold Memory.read8
    rw [(transfer_frame s.mem p q 2).cells _ apart]
  intro i
  have hi : i.val < 17 := i.isLt
  rw [prefix_memory,read8_write8,← data i]
  by_cases endByte : i.val = 16
  · rw [endByte,if_pos (by rfl)]
    exact last
  · have apart' : addr (s.readReg64 .x26) i.val ≠ s.readReg64 .x26 + 16 :=
      addr_ne q (show i.val < 16 by omega) (by decide)
    rw [if_neg apart']
    exact transfer_read s.mem p q 2 (by decide) _ (by omega)

#print axioms transfer_frame
#print axioms transfer_read
#print axioms transfer_data
#print axioms second_read
#print axioms pair_words
#print axioms begin_memory
#print axioms first_data
#print axioms prefix_memory
#print axioms prefix_data

end Crypto.BlsXmd.ARM64
