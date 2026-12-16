import Proofs.KzgExtendedCells.X86Edges
import Proofs.KzgExtendedCells.X86Encoding
import Proofs.KzgExtendedCells.PadMemory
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
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside stackRegion_slice)

theorem saved_base (s : Cpu) : (outerSaves s).base = savedBase s := by
  unfold outerSaves frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem Invocation.outside {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s)
    {p : Val} (away : ¬(frame s).Contains p) : (framed s).mem.read p = s.mem.read p := by
  have fit : 344 + 48 ≤ (frame s).bytes := by change 392 ≤ 392; decide
  have d := Crypto.ARM64.Imported.caller_outside_delta _ (regionSlice_valid _ _ _ c.frame_valid fit) p
    (fun hit => away (regionSlice_inside _ _ _ c.frame_valid fit _ hit))
  rw [show Crypto.HMACSHA256.regionSlice (frame s) 344 48 = outerSaves s from rfl,saved_base] at d
  exact frame_saved_outside .entry s p d

structure Copies (s u : Cpu) : Prop where
  vals : u.regs.get .rbx = s.regs.get .rsi
  roots : u.regs.get .rbp = s.regs.get .rdx
  dst : u.regs.get .r12 = s.regs.get .rcx

structure Pad (profile : Profile) (base : Val) (s u : Cpu) (i : Nat) : Prop where
  pc : u.rip = base + (if i < 16384 then 30#64 else 52#64)
  stack : u.regs.get .rsp = s.regs.get .rsp - 56#64
  live : u.ms = none
  platform : abiPlatform u = abiPlatform s
  copies : Copies s u
  src : u.regs.get .rdi = (coeff s).base
  low : u.regs.get .rsi = (poly s).base
  high : u.regs.get .rcx = 0
  left : u.regs.get .rax = BitVec.ofNat 64 (8 * (16384 - i))
  hold : ∀ p, (outerSaves s).Contains p → u.mem.read p = (framed s).mem.read p
  fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p
  result : Padding (coeff s) (poly s) (byteView s.mem) (byteView u.mem) true i

variable {profile : Profile} {base : Val} {s u : Cpu} {i : Nat} (c : Invocation profile base s) (p : Pad profile base s u i)

include c
theorem Invocation.coeff_valid : (coeff s).Valid := c.fixedValid _ coeff_listed

theorem Invocation.coeff_in (p : Val) (hit : (coeff s).Contains p) :
    (scope profile base s).shared p := ⟨_,coeff_listed,hit⟩

include p
theorem Pad.coeff_cell (r : Val) (hit : (coeff s).Contains r) :
    (byteView u.mem).cells r = (byteView s.mem).cells r :=
  same_cell_of_read (p.fixed _ coeff_listed r hit)

theorem Pad.read (hi : i < 16384) :
    (byteView u.mem).read64 (limb (coeff s) (current true i)) = (byteView s.mem).read64 (limb (coeff s) (current true i)) :=
  read64_eq_of_cells _ (fun j => p.coeff_cell c _ (limb_byte c.coeff_valid (by
    change 8 * current true i + 8 ≤ 131072
    have := current_lt true hi
    omega) j))

omit c p in
theorem index_word (i : Nat) (hi : i < 16384) :
    BitVec.ofNat 64 (8 * (16384 - i)) - 8 = BitVec.ofNat 64 (8 * current true i) := by
  rw [show 8 * (16384 - i) = 8 * current true i + 8 by simp [current]; omega, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem Pad.mem (hi : i < 16384) :
    byteView (padMem u) = storePair (coeff s) (poly s) (byteView u.mem) (current true i) := by
  simp only [padMem,p.left,p.src,p.low,p.high,index_word _ hi,byteView_write64,byteView_read64]
  rw [show (poly s).base + BitVec.ofNat 64 (8 * current true i) + 131072 = limb (poly s) (16384 + current true i) from limb_upper _ _]
  rfl

theorem Pad.stored (hi : i < 16384) :
    Padding (coeff s) (poly s) (byteView s.mem) (byteView (padMem u)) true (i+1) := by
  rw [p.mem c hi]
  exact p.result.store c.polyValid rfl hi (p.read c hi)

theorem Pad.outside (hi : i < 16384) (r : Val) (off : ¬(poly s).Contains r) :
    (padMem u).read r = u.mem.read r := by
  have eq : (byteView (padMem u)).cells r = (byteView u.mem).cells r := by
    rw [p.mem c hi]
    exact storePair.outside c.polyValid rfl (current_lt _ hi) r off
  simpa only [Crypto.X86_64.byteView_read] using Crypto.ARM64.Imported.read8_of_cell _ eq

end Crypto.Kzg.ExtendedCells.X86_64
