import Proofs.KzgFk20.X86Opening
import Proofs.KzgComputeCells.X86ExtendInvoke
import Proofs.KzgExtendedCells.X86Equal
import Proofs.KzgFk20.X86RootsRun
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.ExtendedCells.X86_64 (coeff poly output table scope incoming fixedRegions)

abbrev extendBase (w : Session) := receiver w.adx w.base .extended
def extendProfile (w : Session) : Crypto.Kzg.ExtendedCells.X86_64.Profile := if w.adx then .sha else .baseline
abbrev extendAuthority (w : Session) (b : Bool) (u : Cpu) :=
  Crypto.Kzg.RootsOfUnity.Qualified.X86_64.restrict (w.auth b) (scope w.extendProfile w.extendBase u)

structure ExtendImage (w : Session) (b : Bool) (u : Cpu) : Prop where
  code : Crypto.Kzg.ExtendedCells.X86_64.ComputeCellsImage w.extendProfile w.extendBase (w.extendAuthority b u) u
  fft : Crypto.Kzg.ExtendedCells.X86_64.ComputeCellsFft w.extendProfile w.extendBase (w.extendAuthority b u) u
  valid : ∀ r ∈ (fixedRegions w.extendProfile w.extendBase u).tail, r ≠ coeff u → r.Valid
  read : ∀ r ∈ (fixedRegions w.extendProfile w.extendBase u).tail, r ≠ coeff u → ∀ p, r.Contains p → canonical p = true ∧ (w.auth b).readable p
  apart : ∀ r ∈ (fixedRegions w.extendProfile w.extendBase u).tail, r ≠ coeff u → ∀ p, r.Contains p → ¬(scope w.extendProfile w.extendBase u).exclusive p


open Crypto.Baseline (BorrowScope)
def area (w : Session) (rom : Region → Prop) : BorrowScope where
  shared p := w.req.shared p ∨ ∃ r, rom r ∧ r.Contains p
  exclusive p := w.req.writable p ∨ w.frame.area.Contains p

structure Gate (w : Session) (b : Bool) (u : Cpu) : Prop where
  ready : w.Ready b u
  pc : u.rip = receiver w.adx w.base .extended
  stack : u.regs.get .rsp = w.frame.low - 8#64
  ret : u.mem.readSize .q (u.regs.get .rsp) = link w.base .extended
  live : u.ms = none
  input : u.regs.get .rdi = w.req.coeff
  extended : u.regs.get .rsi = w.req.work
  table : u.regs.get .rdx = w.req.table.base
  output : u.regs.get .rcx = w.req.result

  savedSettings : u.regs.get .rbx = w.req.settings
  savedCoeff : u.regs.get .rbp = w.req.coeff
  savedWork : u.regs.get .r12 = w.req.work
  savedResult : u.regs.get .r13 = w.req.result
  savedProofs : u.regs.get .r14 = w.req.proofs

structure ExtendSetup (w : Session) (b : Bool) (u : Cpu) : Prop where
  room : 400 ≤ w.frame.child
  back : canonical (link w.base .extended) = true
  image : w.ExtendImage b u

theorem Gate.image (a : w.Gate b u) (cfg : w.ExtendSetup b u) : w.ExtendImage b u := cfg.image
theorem Gate.stack_area (a : w.Gate b u) (cfg : w.ExtendSetup b u) :
    Scratch w.frame (Crypto.Kzg.ExtendedCells.X86_64.frame u) := by
  rw [Crypto.Kzg.ExtendedCells.X86_64.frame,Crypto.HMACSHA256.stackRegion,a.stack,BitVec.sub_sub]
  exact w.layout.good.slice (below := 400) (by decide) cfg.room

theorem Gate.coeff_area (a : w.Gate b u) : Crypto.Kzg.ExtendedCells.X86_64.coeff u = w.req.input := by
  rw [Crypto.Kzg.ExtendedCells.X86_64.coeff,a.input]
  rfl

theorem Gate.poly_area (a : w.Gate b u) : Crypto.Kzg.ExtendedCells.X86_64.poly u = w.req.extended := by
  rw [Crypto.Kzg.ExtendedCells.X86_64.poly,a.extended]
  simp [Crypto.Kzg.RootsOfUnity.outputRegion,Request.extended,Crypto.HMACSHA256.regionSlice,Request.scratch]

theorem Gate.table_area (a : w.Gate b u) : Crypto.Kzg.ExtendedCells.X86_64.table u = w.req.table := by
  rw [Crypto.Kzg.ExtendedCells.X86_64.table,a.table]
  rfl

theorem Gate.output_area (a : w.Gate b u) : Crypto.Kzg.ExtendedCells.X86_64.output u = w.req.output := by
  rw [Crypto.Kzg.ExtendedCells.X86_64.output,a.output]
  rfl

theorem Gate.footprint (a : w.Gate b u) (cfg : w.ExtendSetup b u) (p : Address)
    (hp : (scope w.extendProfile w.extendBase u).exclusive p) :
    w.frame.callee.Contains p ∨ w.req.scratch.Contains p ∨ w.req.output.Contains p := by
  rcases hp with stack|tab|pol|out
  · exact .inl ((a.stack_area cfg).inside p stack)
  · exact .inr (.inl (w.layout.valid.table_inside p (a.table_area ▸ tab)))
  · exact .inr (.inl (w.layout.valid.extended_inside p (a.poly_area ▸ pol)))
  · exact .inr (.inr (a.output_area ▸ out))

theorem Gate.write_area (a : w.Gate b u) (cfg : w.ExtendSetup b u) (p : Address)
    (hp : (scope w.extendProfile w.extendBase u).exclusive p) : w.req.writable p ∨ w.frame.area.Contains p := by
  rcases a.footprint cfg p hp with stack|data|out
  · exact .inr (w.layout.child p stack)
  · exact .inl (.inl data)
  · exact .inl (.inr (.inl out))

theorem Gate.fixed_region (a : w.Gate b u) (cfg : w.ExtendSetup b u) (r : Region)
    (hr : r ∈ (fixedRegions w.extendProfile w.extendBase u).tail) :
    r.Valid ∧ ∀ p, r.Contains p → ¬(scope w.extendProfile w.extendBase u).exclusive p ∧ (canonical p = true ∧ (w.auth b).readable p) := by
  have img := a.image cfg
  by_cases same : r = coeff u
  · rw [same,a.coeff_area]
    refine ⟨w.layout.valid.input,fun p hit => ⟨?_,a.ready.read p (.inl (.inl (.inl (.inr hit))))⟩⟩
    intro ex
    rcases a.write_area cfg p ex with mem|stack
    · exact w.layout.valid.fixed p (.inr hit) mem
    · exact w.layout.apart p (.inl (.inr hit)) stack
  exact ⟨img.valid r hr same,fun p hp => ⟨img.apart r hr same p hp,img.read r hr same p hp⟩⟩


structure Location (rom : Region → Prop) (w : Session) (u : Cpu) : Prop where
  constants : ∀ r ∈ (fixedRegions w.extendProfile w.extendBase u).tail, r ≠ coeff u → rom r

theorem Gate.route (a : w.Gate b u) (cfg : w.ExtendSetup b u) (h : Location rom w u) :
    ComputeCells.Delegated (w.area rom) (scope w.extendProfile w.extendBase u) := by
  refine ⟨?_,a.write_area cfg⟩
  intro p hp
  obtain ⟨r,hr,hit⟩ := hp
  have casesList : r = incoming u ∨ r ∈ (fixedRegions w.extendProfile w.extendBase u).tail := List.mem_cons.mp hr
  rcases casesList with rfl|hr
  · have stack : Scratch w.frame (incoming u) := by
      rw [incoming,a.stack]
      exact w.layout.good.link (Nat.le_trans (by decide : 8 ≤ 400) cfg.room)
    exact .inr (.inr (w.layout.child p (stack.inside p hit)))
  by_cases same : r = coeff u
  · rw [same,a.coeff_area] at hit
    exact .inl (.inl (.inr hit))
  exact .inl (.inr ⟨r,h.constants r hr same,hit⟩)

theorem Gate.recover (a : w.Gate b u) (h : ChildReturn u t) :
    Held w.req w.frame t ∧ t.rip = link w.base .extended := by
  refine ⟨⟨?_,h.live,h.settings.trans a.savedSettings,h.coeff.trans a.savedCoeff,h.work.trans a.savedWork,h.result.trans a.savedResult,h.proofs.trans a.savedProofs⟩,h.pc.trans a.ret⟩
  rw [h.stack,a.stack]
  exact BitVec.sub_add_cancel _ _

#print axioms Gate.route

end Session

end Crypto.Kzg.Fk20.X86_64
