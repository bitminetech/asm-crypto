import Proofs.KzgExtendedCells.ARMInvocation
import Proofs.KzgFft.ARMEqual
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)

abbrev Environment (base : Word) (s : State) :=
  Crypto.ARM64.Imported.BorrowEnvironment (scope base s) (fun _ => True)

structure Handoff (base : Word) (s u : State) : Prop where
  pc : u.pc = fftBase base
  stack : u.sp = localStack s
  dest : u.readReg64 .x0 = s.readReg64 .x1
  count : u.readReg64 .x1 = inputAddress base arm64ReversalOrderDelta
  roots : u.readReg64 .x2 = s.readReg64 .x2
  flag : u.readReg64 .x3 = (inverseFlag base).base
  link : u.readReg64 .lr = base + 116#64
  live : u.status = .Running
  fixed : ∀ r ∈ fixedRegions base s, ∀ p, r.Contains p → u.mem.cells p = s.mem.cells p
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → u.mem.canRead p 1 = true
  perm : ∀ p, (scope base s).protected p → u.mem.perm p = s.mem.perm p
  valid : Fft.Canonical (poly s) u.mem 8192
  powers : RootsOfUnity.Prefix u.mem (table s).base 8192 8192

end Crypto.Kzg.ExtendedCells.ARM64
