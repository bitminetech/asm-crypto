import Proofs.KzgExtendedCells.X86Sequence
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read abiPlatform)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_stack framed_pc)
open Crypto.X86_64 (byteView_write64)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.X86_64 (Event)

structure Payload (profile : Profile) (base : Val) (s u : Cpu) (i : Nat) : Prop where
  stable : Stable profile base s u
  roots : Prefix (byteView u.mem) (table s).base 8192 8192
  data : Represents (cells (poly s) (byteView u.mem)) (extended (source s))
  written : Written (output s) (byteView u.mem) (extended (source s)) i

structure Cursor (s u : Cpu) (i : Nat) : Prop where
  src : u.regs.get .rbx = (slot (poly s) i).base
  dst : u.regs.get .r12 = (slot (output s) i).base
  left : u.regs.get .r13 = BitVec.ofNat 64 (8192 - i)

def position (base : Val) (i : Nat) := base + (if i < 8192 then 123#64 else 148#64)

structure Loop (profile : Profile) (base : Val) (s u : Cpu) (i : Nat) : Prop where
  payload : Payload profile base s u i
  cursor : Cursor s u i
  pc : u.rip = position base i
  done : i = 8192 → u.regs.get .rax = 0#64
  stack : u.regs.get .rsp = s.regs.get .rsp - 56#64

structure Issued (profile : Profile) (base : Val) (s u : Cpu) (i : Nat) : Prop where
  payload : Payload profile base s u i
  cursor : Cursor s u i
  entry : EncoderEntry profile base s u i

structure Encoded (profile : Profile) (base : Val) (s u : Cpu) (i : Nat) : Prop where
  payload : Payload profile base s u (i+1)
  cursor : Cursor s u i
  pc : u.rip = base + 134#64
  zero : u.regs.get .rax = 0#64
  stack : u.regs.get .rsp = s.regs.get .rsp - 56#64

variable {profile : Profile} {base : Val} {s u out : Cpu} {i tick : Nat}

theorem Payload.keep (c : Invocation profile base s) (p : Payload profile base s u i)
    (h : Stable profile base s out) (same : Preserved s (byteView u.mem) (byteView out.mem)) :
    Payload profile base s out i :=
  ⟨h,prefix_cells c.tableValid p.roots same.tableEq,same_array c.polyValid rfl p.data same.polyEq,
    Written.keep c.outputValid rfl p.written same.outputEq⟩

theorem advance_slot (r : Region) (i : Nat) :
    (slot r i).base + 32#64 = (slot r (i+1)).base := by
  change r.base + BitVec.ofNat 64 (32 * i) + 32#64 = r.base + BitVec.ofNat 64 (32 * (i+1))
  rw [Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

theorem Encoded.next_pc (p : Encoded profile base s u i) (hi : i < 8192) :
    (nextOut u).rip = position base (i+1) := by
  change (if u.regs.get .r13 - 1 = 0 then u.rip + 14 else u.rip - 11) = _
  rw [p.cursor.left,p.pc,count_dec hi,position]
  have h : (BitVec.ofNat 64 (8192 - (i+1)) = 0) ↔ ¬i+1 < 8192 := by rw [count_end (by decide)];omega
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  split <;> split <;> first | rfl | tauto

theorem Stable.plain {c : Invocation profile base s} {env : Environment c} {events : Trace}
    (h : Stable profile base s u) (run : Step (c := c) env tick u events out)
    (live : out.ms = none) (same : Crypto.Baseline.KeepsBorrowed (scope profile base s) u.mem.read out.mem.read) :
    Stable profile base s out ∧ Preserved s (byteView u.mem) (byteView out.mem) := by
  refine ⟨⟨live,run.platform.trans h.platform,?_,?_⟩,?_,?_,?_⟩
  · exact fun p hit => (same p (.inr (.inl (c.outer_saves_inside p hit)))).trans (h.saved p hit)
  · exact fun r l p hit => (same p (.inl ⟨_,l,hit⟩)).trans (h.fixed _ l p hit)
  · exact fun p hit => same_cell_of_read (same p (.inr (.inr (.inr (.inl hit)))))
  · exact fun p hit => same_cell_of_read (same p (.inr (.inr (.inl hit))))
  · exact fun p hit => same_cell_of_read (same p (.inr (.inr (.inr (.inr hit)))))

end Crypto.Kzg.ExtendedCells.X86_64
