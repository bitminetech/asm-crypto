import Proofs.KzgExtendedCells.ARMEdges
import Proofs.KzgExtendedCells.ARMEncoding
import Proofs.KzgExtendedCells.PadMemory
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
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Arm64 (State Reg)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_canWrite)
open Crypto.ARM64.Imported (CPUProjection)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
structure FixedCPU (before after : State) : Prop where
  x18 : after.readReg64 .x18 = before.readReg64 .x18
  vectors : after.vregs = before.vregs
  fpsr : after.fpsr = before.fpsr
  tls : after.tpidrEl0 = before.tpidrEl0

theorem FixedCPU.trans {a b c : State} (first : FixedCPU a b) (last : FixedCPU b c) : FixedCPU a c :=
  ⟨last.x18.trans first.x18, last.vectors.trans first.vectors, last.fpsr.trans first.fpsr, last.tls.trans first.tls⟩

theorem FixedCPU.of_projection {a b : State} (same : CPUProjection a = CPUProjection b) : FixedCPU a b :=
  ⟨(congrArg (·.readReg64 .x18) same).symm, (congrArg State.vregs same).symm,
    (congrArg State.fpsr same).symm, (congrArg State.tpidrEl0 same).symm⟩

structure Copies (s u : State) : Prop where
  vals : u.readReg64 .x19 = s.readReg64 .x1
  roots : u.readReg64 .x20 = s.readReg64 .x2
  dst : u.readReg64 .x21 = s.readReg64 .x3

structure Pad (base : Word) (s u : State) (i : Nat) : Prop where
  pc : u.pc = base + (if i < 16384 then 48#64 else 80#64)
  stack : u.sp = localStack s
  live : u.status = .Running
  platform : FixedCPU s u
  copies : Copies s u
  src : u.readReg64 .x0 = limb (coeff s) i
  low : u.readReg64 .x1 = limb (poly s) i
  high : u.readReg64 .x9 = limb (poly s) (16384 + i)
  left : u.readReg64 .x10 = BitVec.ofNat 64 (16384 - i)
  hold : ∀ p, (savedArea s).Contains p → u.mem.cells p = (frameMem s 96).cells p
  fixed : ∀ r ∈ fixedRegions base s, ∀ p, r.Contains p → u.mem.cells p = s.mem.cells p
  write : ∀ j, j < 32768 → u.mem.canWrite (limb (poly s) j) 8 = true
  result : Padding (coeff s) (poly s) s.mem u.mem false i

variable {base : Word} {s u : State} {i : Nat} (c : Invocation base s) (p : Pad base s u i)

include c
theorem Invocation.coeff_valid : (coeff s).Valid := c.fixedValid _ coeff_listed

theorem Invocation.coeff_in (p : Word) (hit : (coeff s).Contains p) :
    (scope base s).shared p := ⟨_,coeff_listed,hit⟩

include p
theorem Pad.coeff_cell (r : Word) (hit : (coeff s).Contains r) :
    u.mem.cells r = s.mem.cells r :=
  p.fixed _ coeff_listed r hit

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
  exact c.fixedRead _ coeff_listed r hit


theorem Pad.mem (hi : i < 16384) :
    padMem u = storePair (coeff s) (poly s) u.mem (current false i) := by
  rw [padMem,p.src,p.low,p.high]
  rfl

theorem Pad.stored (hi : i < 16384) :
    Padding (coeff s) (poly s) s.mem (padMem u) false (i+1) := by
  rw [p.mem c hi]
  exact p.result.store c.polyValid rfl hi (p.read c hi)

theorem Pad.outside (hi : i < 16384) (r : Word) (off : ¬(poly s).Contains r) :
    (padMem u).cells r = u.mem.cells r := by
  rw [p.mem c hi]
  exact storePair.outside c.polyValid rfl (current_lt _ hi) r off

end Crypto.Kzg.ExtendedCells.ARM64
