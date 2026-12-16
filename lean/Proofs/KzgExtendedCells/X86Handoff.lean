import Proofs.KzgExtendedCells.X86Invocation
import Proofs.KzgFft.X86Equal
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

def outerSaves (s : Cpu) := regionSlice (frame s) 344 48
def Environment {profile : Profile} {base : Val} {s : Cpu} (_ : Invocation profile base s) :=
  Crypto.X86_64.Environment (scope profile base s)

structure FftReady (profile : Profile) (base : Val) (s out : Cpu) : Prop where
  pc : out.rip = fftBase base
  live : out.ms = none
  stack : out.regs.get .rsp = childStack s
  dest : out.regs.get .rdi = s.regs.get .rsi
  length : out.regs.get .rsi = (orderRegion profile base).base
  roots : out.regs.get .rdx = s.regs.get .rdx
  flag : out.regs.get .rcx = (inverseFlag base).base
  link : out.mem.readSize .q (out.regs.get .rsp) = base + 95#64

structure Handoff (profile : Profile) (base : Val) (s u : Cpu) : Prop extends FftReady profile base s u where
  fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p
  valid : Fft.Canonical (poly s) (byteView u.mem) 8192
  powers : RootsOfUnity.Prefix (byteView u.mem) (table s).base 8192 8192

end Crypto.Kzg.ExtendedCells.X86_64
