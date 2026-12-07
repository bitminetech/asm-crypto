import Proofs.BlsPsi2.RISCVAfterScale
import Proofs.BlsPsi2.RISCVFinite

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.Keccak256 (byteLength)

def outputCoordinate (y : Bool) : Fin 3 := if y then 1 else 0
def selectedDst (c : CPU) (y : Bool) : Region := coordinateArea (pointArea c).base (outputCoordinate y)

structure BeforeSelect {base : Addr} (c : Invocation base) (y : Bool) (s : CPU) : Prop where
  pc : s.pc = base+BitVec.ofNat 64 (if y then 128 else 88)
  point : s.reg 9 = c.cpu.reg 10
  mask : s.reg 18 = finiteMask (finite c.cpu)
  stack : s.reg 2 = c.cpu.reg 2-304#64
  ctx : Context c s

def selectCPU (y : Bool) (s : CPU) : CPU := runDecoded (selectArgs y) s
def selectedCPU (y : Bool) (s : CPU) : CPU := selectionMany (selectCPU y s) 12

def selectedTrace (y : Bool) (s : CPU) : List (List Access) :=
  observations (selectArgs y) s ++
    selectionSchedule (s.pc+BitVec.ofNat 64 (if y then 12 else 10))
      (s.reg 9+BitVec.ofNat 64 (if y then 96 else 0)) (s.reg 9+192#64) 12

structure SelectEntry {base : Addr} (c : Invocation base) (y : Bool) (s : CPU) : Prop where
  pc : s.pc = base+BitVec.ofNat 64 (selectSite y)
  point : s.reg 9 = c.cpu.reg 10
  stack : s.reg 2 = c.cpu.reg 2-304#64
  count : s.reg 12 = 12#64
  mask : s.reg 15 = finiteMask (finite c.cpu)
  dst : s.reg 13 = (selectedDst c.cpu y).base
  src : s.reg 14 = (temporary (pointArea c.cpu).base).base
  ctx : Context c s

theorem select_entry {base : Addr} {c : Invocation base} {y : Bool} {s : CPU} (before : BeforeSelect c y s) :
    SelectEntry c y (selectCPU y s) := by
  have args := select_arguments s y
  have initial := select_setup_replay y before.pc (before.ctx.mapped.loaded .wrapper) (before.ctx.mapped.grants .wrapper)
  refine ⟨?_,args.1.point.trans before.point,args.1.stack.trans before.stack,
    args.2.2.2.2,args.2.2.2.1.trans before.mask,?_,?_,before.ctx.advance initial⟩
  · exact args.1.pc.trans (by rw [before.pc,BitVec.add_assoc]; cases y <;> rfl)
  · exact args.2.1.trans (by rw [before.point]; cases y <;> simp [selectedDst,outputCoordinate,coordinateArea,
      Crypto.HMACSHA256.regionSlice,pointArea,BitVec.add_zero] <;> rfl)
  · exact args.2.2.1.trans (by rw [before.point]; rfl)

theorem select_rights {base : Addr} {c : Invocation base} {y : Bool} {s : CPU} (e : SelectEntry c y s) :
    RegionRights s := by
  have dst : copiedRegion (s.reg 13) 12 = selectedDst c.cpu y := by rw [e.dst]; rfl
  have src : copiedRegion (s.reg 14) 12 = temporary (pointArea c.cpu).base := by rw [e.src]; rfl
  have dstValid : (selectedDst c.cpu y).Valid := coordinate_valid c.point.extent (outputCoordinate y)
  have srcValid : (temporary (pointArea c.cpu).base).Valid := coordinate_valid c.point.extent 2
  have includeD (p : Addr) : (selectedDst c.cpu y).Contains p → (pointArea c.cpu).Contains p :=
    coordinate_inside c.point.extent (outputCoordinate y) p
  have includeS (p : Addr) : (temporary (pointArea c.cpu).base).Contains p → (pointArea c.cpu).Contains p :=
    coordinate_inside c.point.extent 2 p
  have aligned (i : Fin 3) : (coordinateArea (pointArea c.cpu).base i).base.toNat % 8 = 0 := by
    change ((pointArea c.cpu).base+BitVec.ofNat 64 (96 * i.val)).toNat % 8 = 0
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),BitVec.toNat_ofNat]
    have pt := c.point.aligned
    have off : 96 * i.val < 2^64 := by have := i.isLt; omega
    rw [Nat.mod_eq_of_lt off]
    omega
  have absent : (temporary (pointArea c.cpu).base).Disjoint (selectedDst c.cpu y) :=
    temporary_disjoint c.point.extent (by cases y <;> decide +kernel)
  refine ⟨dst.symm ▸ dstValid,src.symm ▸ srcValid,?_,?_,?_,?_⟩
  · rw [dst,src]
    exact fun a h => absent a h.symm
  · intro i fits
    rw [e.dst]
    exact range_read dstValid (aligned (outputCoordinate y))
      (fun p hp => e.ctx.canRead p (c.readPoint p (includeD p hp))) (8 * i) (by omega) (by change 8 * i + 8 ≤ 96; omega)
  · intro i fits
    rw [e.src]
    exact range_read srcValid (aligned 2)
      (fun p hp => e.ctx.canRead p (c.readPoint p (includeS p hp))) (8 * i) (by omega) (by change 8 * i + 8 ≤ 96; omega)
  · intro i fits
    rw [e.dst]
    exact range_write dstValid (aligned (outputCoordinate y))
      (fun p hp => e.ctx.canWrite p (c.writePoint p (includeD p hp))) (8 * i) (by omega) (by change 8 * i + 8 ≤ 96; omega)

private theorem select_text {base : Addr} {c : Invocation base} {y : Bool} {s : CPU} (e : SelectEntry c y s) :
    SelectionText base s := by
  have code := (e.ctx.mapped.sail .wrapper).window.noWrap
  have dst : copiedRegion (s.reg 13) 12 = selectedDst c.cpu y := by rw [e.dst]; rfl
  refine ⟨?_,e.ctx.mapped.loaded .wrapper,e.ctx.mapped.grants .wrapper,?_⟩
  · change base.toNat + byteLength riscvInstructions ≤ _
    change base.toNat + (byteLength riscvInstructions+2) ≤ _ at code
    omega
  · rw [dst]
    intro p both
    have inside : (Image.wrapper.extent c.cpu base).Contains p := by
      have left := both.1
      change base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + byteLength riscvInstructions at left
      change base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + (byteLength riscvInstructions+2)
      omega
    exact c.separated p (.inl (coordinate_inside c.point.extent (outputCoordinate y) p both.2))
      (.inl ⟨.wrapper,inside⟩)

theorem select_stage {base : Addr} {c : Invocation base} {y : Bool} {s : CPU} (before : BeforeSelect c y s) :
    Replay riscvInstructions base s (selectedTrace y s) (selectedCPU y s) ∧
      Selected (selectCPU y s) (selectedCPU y s) (finite c.cpu) 12 ∧ Context c (selectedCPU y s) := by
  have entry := select_entry before
  have p := select_arguments s y
  have setup := select_setup_replay y before.pc (before.ctx.mapped.loaded .wrapper) (before.ctx.mapped.grants .wrapper)
  have loop := many_replay y (finite c.cpu) entry.pc (select_text entry) (select_rights entry)
    entry.mask entry.count 12 (by decide)
  have cpuPC : (selectCPU y s).pc = s.pc+BitVec.ofNat 64 (if y then 12 else 10) := by
    have exactPC := p.1.pc
    cases y <;> exact exactPC
  have cpuDst : (selectCPU y s).reg 13 = s.reg 9+BitVec.ofNat 64 (if y then 96 else 0) := by
    have precise := p.2.1
    cases y
    · exact precise.trans (BitVec.add_zero _).symm
    · exact precise
  have cpuSrc : (selectCPU y s).reg 14 = s.reg 9+192#64 := p.2.2.1
  rw [cpuPC,cpuDst,cpuSrc] at loop
  have path := append_replay setup loop
  exact ⟨path,many_selected _ (select_rights entry) _ entry.mask entry.count _ (by decide),before.ctx.advance path⟩

end Crypto.BlsPsi2.RISCV64
