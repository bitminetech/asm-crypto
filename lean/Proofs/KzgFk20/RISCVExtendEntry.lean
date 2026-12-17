import Proofs.KzgFk20.RISCVOpening
import Proofs.KzgComputeCells.RISCVExtendInvoke
import Proofs.KzgExtendedCells.RISCVEqual
import Proofs.KzgFk20.RISCVExtendRead
import Proofs.KzgFk20.RISCVRootsRun
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : CPU}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Kzg.ExtendedCells.RISCV64 (coeff poly output table scope fixedRegion constants)

abbrev extendBase (w : Session) := receiver w.base .extended

structure ExtendImage (w : Session) (b : Bool) (u : CPU) : Prop where
  code : Crypto.Kzg.ExtendedCells.RISCV64.ComputeCellsImage w.extendBase u
  valid : ∀ r ∈ constants w.extendBase u, r ≠ coeff u → r.Valid
  read : ∀ r ∈ constants w.extendBase u, r ≠ coeff u → ∀ p, r.Contains p → u.mem.canRead p 1 = true
  apart : ∀ r ∈ constants w.extendBase u, r ≠ coeff u → ∀ p, r.Contains p → ¬(scope w.extendBase u).exclusive p
  parent : (Crypto.Kzg.ExtendedCells.RISCV64.codeRegion w.extendBase).Valid
  reversal : (Crypto.Kzg.ExtendedCells.RISCV64.reversalRegion w.extendBase).Valid
  roots : ∀ i, (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (Crypto.Kzg.ExtendedCells.RISCV64.rootsBase w.extendBase) i).Valid
  disjoint : ∀ p, (Crypto.Kzg.ExtendedCells.RISCV64.codeRegion w.extendBase).Contains p ∨
    (Crypto.Kzg.ExtendedCells.RISCV64.reversalRegion w.extendBase).Contains p ∨
    (∃ i, (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (Crypto.Kzg.ExtendedCells.RISCV64.rootsBase w.extendBase) i).Contains p) →
      ¬(scope w.extendBase u).exclusive p


open Crypto.Baseline (BorrowScope)
def area (w : Session) (rom : Region → Prop) : BorrowScope where
  shared p := w.req.shared p ∨ ∃ r, rom r ∧ r.Contains p
  exclusive p := w.req.writable p ∨ w.frame.area.Contains p

structure Gate (w : Session) (b : Bool) (u : CPU) : Prop where
  ready : w.Ready b u
  pc : u.pc = receiver w.base .extended
  stack : u.reg 2#5 = w.frame.low
  ret : u.reg 1#5 = link w.base .extended
  live : True
  input : u.reg 10#5 = w.req.coeff
  extended : u.reg 11#5 = w.req.work
  table : u.reg 12#5 = w.req.table.base
  output : u.reg 13#5 = w.req.result

  savedSettings : u.reg 9#5 = w.req.settings
  savedCoeff : u.reg 18#5 = w.req.coeff
  savedWork : u.reg 19#5 = w.req.work
  savedResult : u.reg 20#5 = w.req.result
  savedProofs : u.reg 21#5 = w.req.proofs

structure ExtendSetup (w : Session) (b : Bool) (u : CPU) : Prop where
  room : 592 ≤ w.frame.child
  back : (link w.base .extended).toNat % 2 = 0
  image : w.ExtendImage b u

theorem Gate.image (a : w.Gate b u) (cfg : w.ExtendSetup b u) : w.ExtendImage b u := cfg.image
theorem Gate.stack_area (a : w.Gate b u) (cfg : w.ExtendSetup b u) :
    Scratch w.frame (Crypto.Kzg.ExtendedCells.RISCV64.frame u) := by
  rw [Crypto.Kzg.ExtendedCells.RISCV64.frame,Crypto.HMACSHA256.stackRegion,a.stack]
  exact w.layout.good.slice (below := 592) (by decide) cfg.room

theorem Gate.coeff_area (a : w.Gate b u) : Crypto.Kzg.ExtendedCells.RISCV64.coeff u = w.req.input := by
  rw [Crypto.Kzg.ExtendedCells.RISCV64.coeff,a.input]
  rfl

theorem Gate.poly_area (a : w.Gate b u) : Crypto.Kzg.ExtendedCells.RISCV64.poly u = w.req.extended := by
  rw [Crypto.Kzg.ExtendedCells.RISCV64.poly,a.extended]
  simp [Crypto.Kzg.RootsOfUnity.outputRegion,Request.extended,Crypto.HMACSHA256.regionSlice,Request.scratch]

theorem Gate.table_area (a : w.Gate b u) : Crypto.Kzg.ExtendedCells.RISCV64.table u = w.req.table := by
  rw [Crypto.Kzg.ExtendedCells.RISCV64.table,a.table]
  rfl

theorem Gate.output_area (a : w.Gate b u) : Crypto.Kzg.ExtendedCells.RISCV64.output u = w.req.output := by
  rw [Crypto.Kzg.ExtendedCells.RISCV64.output,a.output]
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
    (hr : r ∈ constants w.extendBase u) :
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


structure Location (rom : Region → Prop) (w : Session) (u : CPU) : Prop where
  constants : ∀ r ∈ constants w.extendBase u, r ≠ coeff u → rom r
  parent : rom (Crypto.Kzg.ExtendedCells.RISCV64.codeRegion w.extendBase)
  reversal : rom (Crypto.Kzg.ExtendedCells.RISCV64.reversalRegion w.extendBase)
  roots : ∀ i, rom (Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.codeArea (Crypto.Kzg.ExtendedCells.RISCV64.rootsBase w.extendBase) i)

theorem Gate.route (a : w.Gate b u) (cfg : w.ExtendSetup b u) (h : Location rom w u) :
    ComputeCells.Delegated (w.area rom) (scope w.extendBase u) := by
  refine ⟨?_,a.write_area cfg⟩
  intro p hp

  rcases hp with own|rev|⟨i,root⟩|⟨r,hr,hit⟩
  · exact .inl (.inr ⟨_,h.parent,own⟩)
  · exact .inl (.inr ⟨_,h.reversal,rev⟩)
  · exact .inl (.inr ⟨_,h.roots i,root⟩)
  by_cases same : r = coeff u
  · rw [same,a.coeff_area] at hit
    exact .inl (.inl (.inr hit))
  exact .inl (.inr ⟨r,h.constants r hr same,hit⟩)

theorem Gate.recover (a : w.Gate b u) (h : ChildReturn u t) :
    Held w.req w.frame t ∧ t.pc = link w.base .extended := by
  refine ⟨⟨?_,trivial,h.settings.trans a.savedSettings,h.coeff.trans a.savedCoeff,h.work.trans a.savedWork,h.result.trans a.savedResult,h.proofs.trans a.savedProofs⟩,h.pc.trans a.ret⟩
  rw [h.stack,a.stack]

#print axioms Gate.route

end Session

end Crypto.Kzg.Fk20.RISCV64
