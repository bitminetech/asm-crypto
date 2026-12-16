import Proofs.KzgExtendedCells.RISCVEdges
import Proofs.KzgExtendedCells.RISCVEncoding
import Proofs.KzgExtendedCells.PadMemory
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
theorem saves_base (s : CPU) : (saves s).base = s.reg 2#5 - 112#64 := by
  unfold saves frame
  rw [stackRegion_slice _ _ _ _ (by decide)]

open Crypto.HMACSHA256.RISCV64 (enteredFrame_outside enteredFrame_reg)

theorem Invocation.outside {base : Addr} {s : CPU} (c : Invocation base s) {p : Addr}
    (away : ¬(frame s).Contains p) : (framed 0 s).mem.cells p = s.mem.cells p := by
  have fit : 480 + 112 ≤ (frame s).bytes := by change 592 ≤ 592;decide
  have h := caller_outside_delta _ (regionSlice_valid _ _ _ c.frame_valid fit) p
    (fun hit => away (regionSlice_inside _ _ _ c.frame_valid fit _ hit))
  rw [show Crypto.HMACSHA256.regionSlice (frame s) 480 112 = saves s from rfl,saves_base] at h
  rw [(entered_frame_matches s).1]
  apply enteredFrame_outside
  simpa [Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize,
    Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset] using Nat.le_trans (by decide : 104 ≤ 112) h

structure Copies (s u : CPU) : Prop where
  vals : u.reg 9#5 = s.reg 11#5
  roots : u.reg 18#5 = s.reg 12#5
  dst : u.reg 19#5 = s.reg 13#5

structure Pad (base : Addr) (s u : CPU) (i : Nat) : Prop where
  pc : u.pc = base + (if i < 16384 then 42#64 else 60#64)
  stack : u.reg 2#5 = s.reg 2#5 - 112#64
  copies : Copies s u
  src : u.reg 10#5 = limb (coeff s) i
  low : u.reg 11#5 = limb (poly s) i
  high : u.reg 14#5 = limb (poly s) (16384 + i)
  left : u.reg 15#5 = BitVec.ofNat 64 (16384 - i)
  hold : ∀ p, (saves s).Contains p → u.mem.cells p = (framed 0 s).mem.cells p
  fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p
  write : ∀ j, j < 32768 → u.mem.canWrite (limb (poly s) j) 8 = true
  result : Padding (coeff s) (poly s) s.mem u.mem false i

variable {base : Addr} {s u : CPU} {i : Nat} (c : Invocation base s) (p : Pad base s u i)

include c
theorem Invocation.coeff_valid : (coeff s).Valid := c.poolValid _ coeff_listed

theorem Invocation.coeff_in (p : Addr) (hit : (coeff s).Contains p) :
    (scope base s).shared p := (.inr (.inr (.inr ⟨_,coeff_listed,hit⟩)))

include p
theorem Pad.coeff_cell (r : Addr) (hit : (coeff s).Contains r) :
    u.mem.cells r = s.mem.cells r :=
  p.fixed r (c.coeff_in r hit)

theorem Pad.read (hi : i < 16384) :
    u.mem.read64 (limb (coeff s) (current false i)) = s.mem.read64 (limb (coeff s) (current false i)) :=
  read64_eq_of_cells _ (fun j => p.coeff_cell c _ (limb_byte c.coeff_valid (by
    change 8 * current false i + 8 ≤ 131072
    have := current_lt false hi
    omega) j))

theorem Pad.readable (hi : i < 16384) :
    u.mem.canRead (limb (coeff s) i) 8 = true := by
  have fit : 8 * i + 8 ≤ (coeff s).bytes := by change 8 * i + 8 ≤ 131072; omega
  apply caller_region_read _ _ c.coeff_valid _ _ _ fit
  intro r hit
  rw [canRead_cells_eq _ s.mem _ 1 (by
    intro j hj
    have : j = 0 := by omega
    subst j
    simpa using p.coeff_cell c r hit)]
  exact c.poolRead _ coeff_listed r hit


theorem Pad.mem (hi : i < 16384) :
    padMem u = storePair (coeff s) (poly s) u.mem (current false i) := by
  rw [padMem,p.src,p.low,p.high]
  rfl

theorem Pad.stored (hi : i < 16384) :
    Padding (coeff s) (poly s) s.mem (padMem u) false (i+1) := by
  rw [p.mem c hi]
  exact p.result.store c.polyValid rfl hi (p.read c hi)

theorem Pad.outside (hi : i < 16384) (r : Addr) (off : ¬(poly s).Contains r) :
    (padMem u).cells r = u.mem.cells r := by
  rw [p.mem c hi]
  exact storePair.outside c.polyValid rfl (current_lt _ hi) r off

end Crypto.Kzg.ExtendedCells.RISCV64
