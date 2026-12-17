import Proofs.KzgFk20.ARMOpening
import Proofs.KzgComputeCells.ARMExtendInvoke
import Proofs.KzgExtendedCells.ARMEqual
import Proofs.KzgFk20.ARMExtendRead
import Proofs.KzgFk20.ARMRootsRun
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : State}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.ExtendedCells.ARM64 (coeff poly output table scope fixedRegions)

abbrev extendBase (w : Session) := receiver w.base .extended

structure ExtendImage (w : Session) (b : Bool) (u : State) : Prop where
  code : Crypto.Kzg.ExtendedCells.ARM64.ComputeCellsImage w.extendBase u
  valid : ∀ r ∈ fixedRegions w.extendBase u, r ≠ coeff u → r.Valid
  read : ∀ r ∈ fixedRegions w.extendBase u, r ≠ coeff u → ∀ p, r.Contains p → u.mem.canRead p 1 = true
  apart : ∀ r ∈ fixedRegions w.extendBase u, r ≠ coeff u → ∀ p, r.Contains p → ¬(scope w.extendBase u).exclusive p


open Crypto.Baseline (BorrowScope)
def area (w : Session) (rom : Region → Prop) : BorrowScope where
  shared p := w.req.shared p ∨ ∃ r, rom r ∧ r.Contains p
  exclusive p := w.req.writable p ∨ w.frame.area.Contains p

structure Gate (w : Session) (b : Bool) (u : State) : Prop where
  ready : w.Ready b u
  pc : u.pc = receiver w.base .extended
  stack : u.sp = w.frame.low
  ret : u.readReg64 .lr = link w.base .extended
  live : u.status = .Running
  input : u.readReg64 .x0 = w.req.coeff
  extended : u.readReg64 .x1 = w.req.work
  table : u.readReg64 .x2 = w.req.table.base
  output : u.readReg64 .x3 = w.req.result

  savedSettings : u.readReg64 .x19 = w.req.settings
  savedCoeff : u.readReg64 .x20 = w.req.coeff
  savedWork : u.readReg64 .x21 = w.req.work
  savedResult : u.readReg64 .x22 = w.req.result
  savedProofs : u.readReg64 .x23 = w.req.proofs

structure ExtendSetup (w : Session) (b : Bool) (u : State) : Prop where
  room : 464 ≤ w.frame.child
  back : (link w.base .extended).toNat % 4 = 0
  image : w.ExtendImage b u

theorem Gate.image (a : w.Gate b u) (cfg : w.ExtendSetup b u) : w.ExtendImage b u := cfg.image
theorem Gate.stack_area (a : w.Gate b u) (cfg : w.ExtendSetup b u) :
    Scratch w.frame (Crypto.Kzg.ExtendedCells.ARM64.frame u) := by
  rw [Crypto.Kzg.ExtendedCells.ARM64.frame,Crypto.HMACSHA256.stackRegion,a.stack]
  exact w.layout.good.slice (below := 464) (by decide) cfg.room

theorem Gate.coeff_area (a : w.Gate b u) : Crypto.Kzg.ExtendedCells.ARM64.coeff u = w.req.input := by
  rw [Crypto.Kzg.ExtendedCells.ARM64.coeff,a.input]
  rfl

theorem Gate.poly_area (a : w.Gate b u) : Crypto.Kzg.ExtendedCells.ARM64.poly u = w.req.extended := by
  rw [Crypto.Kzg.ExtendedCells.ARM64.poly,a.extended]
  simp [Crypto.Kzg.RootsOfUnity.outputRegion,Request.extended,Crypto.HMACSHA256.regionSlice,Request.scratch]

theorem Gate.table_area (a : w.Gate b u) : Crypto.Kzg.ExtendedCells.ARM64.table u = w.req.table := by
  rw [Crypto.Kzg.ExtendedCells.ARM64.table,a.table]
  rfl

theorem Gate.output_area (a : w.Gate b u) : Crypto.Kzg.ExtendedCells.ARM64.output u = w.req.output := by
  rw [Crypto.Kzg.ExtendedCells.ARM64.output,a.output]
  rfl

theorem Gate.footprint (a : w.Gate b u) (cfg : w.ExtendSetup b u) (p : Address)
    (hp : (scope w.extendBase u).exclusive p) :
    w.frame.callee.Contains p ∨ w.req.scratch.Contains p ∨ w.req.output.Contains p := by
  rcases hp with stack|tab|pol|out
  · exact .inl ((a.stack_area cfg).inside p stack)
  · exact .inr (.inl (w.layout.valid.table_inside p (a.table_area ▸ tab)))
  · exact .inr (.inl (w.layout.valid.extended_inside p (a.poly_area ▸ pol)))
  · exact .inr (.inr (a.output_area ▸ out))

theorem Gate.write_area (a : w.Gate b u) (cfg : w.ExtendSetup b u) (p : Address)
    (hp : (scope w.extendBase u).exclusive p) : w.req.writable p ∨ w.frame.area.Contains p := by
  rcases a.footprint cfg p hp with stack|data|out
  · exact .inr (w.layout.child p stack)
  · exact .inl (.inl data)
  · exact .inl (.inr (.inl out))

theorem Gate.fixed_region (a : w.Gate b u) (cfg : w.ExtendSetup b u) (r : Region)
    (hr : r ∈ fixedRegions w.extendBase u) :
    r.Valid ∧ ∀ p, r.Contains p → ¬(scope w.extendBase u).exclusive p ∧ (u.mem.canRead p 1 = true) := by
  have img := a.image cfg
  by_cases same : r = coeff u
  · rw [same,a.coeff_area]
    refine ⟨w.layout.valid.input,fun p hit => ⟨?_,a.ready.read p (.inl (.inl (.inl (.inr hit))))⟩⟩
    intro ex
    rcases a.write_area cfg p ex with mem|stack
    · exact w.layout.valid.fixed p (.inr hit) mem
    · exact w.layout.apart p (.inl (.inr hit)) stack
  exact ⟨img.valid r hr same,fun p hp => ⟨img.apart r hr same p hp,img.read r hr same p hp⟩⟩


structure Location (rom : Region → Prop) (w : Session) (u : State) : Prop where
  constants : ∀ r ∈ fixedRegions w.extendBase u, r ≠ coeff u → rom r

theorem Gate.route (a : w.Gate b u) (cfg : w.ExtendSetup b u) (h : Location rom w u) :
    ComputeCells.Delegated (w.area rom) (scope w.extendBase u) := by
  refine ⟨?_,a.write_area cfg⟩
  intro p hp
  obtain ⟨r,hr,hit⟩ := hp
  by_cases same : r = coeff u
  · rw [same,a.coeff_area] at hit
    exact .inl (.inl (.inr hit))
  exact .inl (.inr ⟨r,h.constants r hr same,hit⟩)

theorem Gate.recover (a : w.Gate b u) (h : ChildReturn u t) :
    Held w.req w.frame t ∧ t.pc = link w.base .extended := by
  refine ⟨⟨?_,h.live,h.settings.trans a.savedSettings,h.coeff.trans a.savedCoeff,h.work.trans a.savedWork,h.result.trans a.savedResult,h.proofs.trans a.savedProofs⟩,h.pc.trans a.ret⟩
  rw [h.stack,a.stack]

#print axioms Gate.route

end Session

end Crypto.Kzg.Fk20.ARM64
