import Proofs.BlsXmd.ARMBytes
import Proofs.BlsXmd.ARMHeader

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 350000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

def fields (n : Address) : Nat → Address
  | 0 => n+24
  | 1 => 24
  | _ => n

theorem header_words (m : Memory) (p n : Address) :
    headerMem m p n = writeWords m p (fields n) 3 := by
  simp [headerMem,writeWords,fields]

theorem header_frame (m : Memory) (p n : Address) :
    Writes m (headerMem m p n) p 24 := by
  rw [header_words]
  exact Writes.words m p (fields n) 3

theorem encoded_packet (m : Memory) (p : Address) (a : ByteArray)
    (bounded : a.size < 2^61) (payload : Holds m (addr p 24) a) :
    EncodedByteList (headerMem m p (BitVec.ofNat 64 a.size)) p (packet a) := by
  refine Holds.encoded (p := p) (v := packet a) ?_ ?_ ?_ ?_
  · exact (header_frame m p (BitVec.ofNat 64 a.size)).after (k := 24) payload (by decide) (by change 24+a.size ≤ 2^64;omega)
  all_goals rw [header_words]
  · have h := writeWords_word m p (fields (BitVec.ofNat 64 a.size)) 3 0 (by decide) (by decide)
    simpa [fields,packet,BitVec.ofNat_add,BitVec.add_comm] using h
  · simpa [fields,packet] using
      writeWords_word m p (fields (BitVec.ofNat 64 a.size)) 3 1 (by decide) (by decide)
  · simpa [fields,packet] using
      writeWords_word m p (fields (BitVec.ofNat 64 a.size)) 3 2 (by decide) (by decide)

variable {s : CPU} {site : HashSite} {a : ByteArray}

theorem packet_memory (s : CPU) (site : HashSite) :
    (packetState site s).mem = headerMem s.mem (s.readReg64 .x22+336) (site.count s) ∧
    (packetState site s).readReg64 .x0 = s.readReg64 .x22+336 ∧
    (packetState site s).readReg64 .x1 = s.readReg64 .x22+site.result.zeroExtend 64 :=
  by simp (config := {decide := true}) [packetState,Arm64.State.setMem,Arm64.State.setPC,
    Arm64.State.writeReg64,Arm64.State.readReg64,RegFile.read,RegFile.write]

theorem hash_encoded (bounded : a.size < 2^61)
    (count : site.count s = BitVec.ofNat 64 a.size)
    (payload : Holds s.mem (s.readReg64 .x22+360) a) :
    EncodedByteList (packetState site s).mem ((packetState site s).readReg64 .x0) (packet a) ∧
    Writes s.mem (packetState site s).mem (s.readReg64 .x22+336) 24 := by
  rw [(packet_memory s site).1,(packet_memory s site).2.1,count]
  refine ⟨encoded_packet s.mem (s.readReg64 .x22+336) a bounded ?_,header_frame s.mem (s.readReg64 .x22+336) _⟩
  rw [addr,BitVec.add_assoc]
  exact payload

theorem count_dst (d : ByteArray) (size : s.readReg64 .x25 = BitVec.ofNat 64 d.size) :
    HashSite.dst.count s =
      BitVec.ofNat 64 (EthLib.Cryptography.Bls.HashToCurve.oversizeDstPrefix ++ d).size := by
  rw [HashSite.count,size,oversize_size,BitVec.ofNat_add,BitVec.add_comm]
  rfl

theorem count_hash (site : HashSite) (payload : site ≠ .dst)
    (p : s.readReg64 .x10 = addr (s.readReg64 .x26) a.size) :
    site.count s = BitVec.ofNat 64 a.size := by
  cases site with
  | dst => contradiction
  | seed | block => simp [HashSite.count,p,addr,address_delta]

#print axioms header_words
#print axioms header_frame
#print axioms encoded_packet
#print axioms packet_memory
#print axioms hash_encoded
#print axioms count_dst
#print axioms count_hash

end Crypto.BlsXmd.ARM64
