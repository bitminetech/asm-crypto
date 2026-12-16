import Proofs.KzgExtendedCells.RISCVSequence
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Reg reg_put Access memoryEvent)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.RISCV64.SailPort

structure Payload (base : Addr) (s u : CPU) (i : Nat) : Prop where
  stable : Stable base s u
  roots : Prefix u.mem (table s).base 8192 8192
  data : Represents (cells (poly s) u.mem) (extended (source s))
  written : Written (output s) u.mem (extended (source s)) i

structure Cursor (s u : CPU) (i : Nat) : Prop where
  src : u.reg 9#5 = (slot (poly s) i).base
  dst : u.reg 19#5 = (slot (output s) i).base
  left : u.reg 20#5 = BitVec.ofNat 64 (8192 - i)

def position (base : Addr) (i : Nat) := base + (if i < 8192 then 124#64 else 146#64)

structure Loop (base : Addr) (s u : CPU) (i : Nat) : Prop where
  payload : Payload base s u i
  cursor : Cursor s u i
  pc : u.pc = position base i
  done : i = 8192 → u.reg 10#5 = 0#64

structure Issued (base : Addr) (s u : CPU) (i : Nat) : Prop where
  payload : Payload base s u i
  cursor : Cursor s u i
  entry : EncoderEntry base s u i

structure Encoded (base : Addr) (s u : CPU) (i : Nat) : Prop where
  payload : Payload base s u (i+1)
  cursor : Cursor s u i
  pc : u.pc = base + 132#64
  zero : u.reg 10#5 = 0#64

variable {base : Addr} {s u out : CPU} {i tick : Nat}

theorem Payload.keep (c : Invocation base s) (p : Payload base s u i)
    (h : Stable base s out) (same : Preserved s u.mem out.mem) :
    Payload base s out i :=
  ⟨h,prefix_cells c.tableValid p.roots same.tableEq,same_array c.polyValid rfl p.data same.polyEq,
    Written.keep c.outputValid rfl p.written same.outputEq⟩

theorem advance_slot (r : Region) (i : Nat) :
    (slot r i).base + 32#64 = (slot r (i+1)).base := by
  change r.base + BitVec.ofNat 64 (32 * i) + 32#64 = r.base + BitVec.ofNat 64 (32 * (i+1))
  rw [Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

theorem Encoded.next_pc (p : Encoded base s u i) (hi : i < 8192) :
    (nextOut u).pc = position base (i+1) := by
  change (if u.reg 20#5 - 1 = 0 then u.pc + 14 else u.pc - 8) = _
  rw [p.cursor.left,p.pc,count_dec hi,position]
  have h : (BitVec.ofNat 64 (8192 - (i+1)) = 0) ↔ ¬i+1 < 8192 := by rw [count_end (by decide)];omega
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  split <;> split <;> first | rfl | tauto

end Crypto.Kzg.ExtendedCells.RISCV64
