import Proofs.KzgExtendedCells.RISCVInvocation
import Proofs.KzgFft.RISCVEqual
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

structure Handoff (base : Addr) (s u : CPU) : Prop where
  pc : u.pc = fftBase base
  stack : u.reg 2#5 = s.reg 2#5 - 112#64
  dest : u.reg 10#5 = s.reg 11#5
  count : u.reg 11#5 = inputAddress base riscvReversalOrderDelta
  roots : u.reg 12#5 = s.reg 12#5
  flag : u.reg 13#5 = (inverseFlag base).base
  link : u.reg 1#5 = base + 100#64
  fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → u.mem.canRead p 1 = true
  write : ∀ p, (scope base s).protected p → s.mem.canWrite p 1 = true → u.mem.canWrite p 1 = true
  valid : Fft.Canonical (poly s) u.mem 8192
  powers : RootsOfUnity.Prefix u.mem (table s).base 8192 8192

end Crypto.Kzg.ExtendedCells.RISCV64
