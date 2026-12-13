import Proofs.BlsPsi2.X86ADXFinite

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def selectedCoordinate (y : Bool) : Fin 3 := if y then 1 else 0
def selectedDst (s : Cpu) (y : Bool) : Region := coordinateArea (pointArea s).base (selectedCoordinate y)

structure BeforeSelect {base : Val} (c : Invocation base) (y : Bool) (s : Cpu) : Prop where
  pc : s.rip = base+BitVec.ofNat 64 (if y then 223 else 161)
  point : s.regs.get .rbx = c.cpu.regs.get .rdi
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp-248#64
  mask : s.regs.get .r12 = finiteMask (finite c.cpu)
  live : s.ms = none
  code : ∀ i : Image, loaded i.bytes (i.address c.cpu base) s

def selectCPU (y : Bool) (s : Cpu) := execute (selectArgs y) s
def selectedCPU (y : Bool) (s : Cpu) := selectionMany (selectCPU y s) 12
def selectedTrace (y : Bool) (s : Cpu) : List Event :=
  localTrace (selectArgs y) s ++ selectionSchedule
    (s.rip+BitVec.ofNat 64 (if y then 16 else 15))
    (s.regs.get .rbx+BitVec.ofNat 64 (if y then 96 else 0)) (s.regs.get .rbx+192#64) 12

structure SelectEntry {base : Val} (c : Invocation base) (y : Bool) (s : Cpu) : Prop where
  pc : s.rip = base+BitVec.ofNat 64 (selectionSite y)
  point : s.regs.get .rbx = c.cpu.regs.get .rdi
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp-248#64
  mask : s.regs.get .r12 = finiteMask (finite c.cpu)
  count : s.regs.get .rcx = 12#64
  dst : s.regs.get .rdi = (selectedDst c.cpu y).base
  src : s.regs.get .rsi = (temporary (pointArea c.cpu).base).base
  live : s.ms = none

theorem select_entry {base : Val} {c : Invocation base} {y : Bool} {s : Cpu} (b : BeforeSelect c y s) :
    SelectEntry c y (selectCPU y s) := by
  have prep := select_arguments s y b.live
  refine ⟨?_,prep.1.point.trans b.point,prep.1.stack.trans b.stack,prep.1.mask.trans b.mask,
    prep.2.2.2,?_,?_,prep.1.live⟩
  · exact prep.1.pc.trans (by rw [b.pc,BitVec.add_assoc]; cases y <;> rfl)
  · exact prep.2.1.trans (by rw [b.point]; cases y <;> simp [selectedDst,selectedCoordinate,coordinateArea,
      Crypto.HMACSHA256.regionSlice,pointArea,BitVec.add_zero] <;> rfl)
  · exact prep.2.2.1.trans (by rw [b.point]; rfl)

theorem select_regions {base : Val} {c : Invocation base} {y : Bool} {s : Cpu} (e : SelectEntry c y s) :
    SelectionRegions s := by
  have dst : copiedRegion (s.regs.get .rdi) 12 = selectedDst c.cpu y := by rw [e.dst]; rfl
  have src : copiedRegion (s.regs.get .rsi) 12 = temporary (pointArea c.cpu).base := by rw [e.src]; rfl
  refine ⟨dst.symm ▸ coordinate_valid c.pointValid _,src.symm ▸ coordinate_valid c.pointValid 2,?_⟩
  rw [dst,src]
  have apart : (temporary (pointArea c.cpu).base).Disjoint (selectedDst c.cpu y) :=
    temporary_disjoint c.pointValid (by cases y <;> decide +kernel)
  exact fun p h => apart p h.symm

theorem select_word_access {base : Val} {c : Invocation base} {y : Bool} {s : Cpu} (e : SelectEntry c y s)
    (i : Nat) (fits : i < 12) :
    WordAccess c.authority (s.regs.get .rdi+BitVec.ofNat 64 (8 * i)) (s.regs.get .rsi+BitVec.ofNat 64 (8 * i)) := by
  have within (a : Fin 3) (p : Val) (w : Bool)
      (inWord : DataByte ⟨w,(coordinateArea (pointArea c.cpu).base a).base+BitVec.ofNat 64 (8 * i),8⟩ p) :
      (pointArea c.cpu).Contains p := by
    have v := coordinate_valid c.pointValid a
    obtain ⟨j,byte,rfl⟩ := inWord
    apply coordinate_inside c.pointValid a
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply caller_region_contains_offset _ v
    change j < 8 at byte
    change 8 * i + j < 96
    omega
  rw [e.dst,e.src]
  exact ⟨fun p h => c.readPoint p (within _ p false h),fun p h => c.readPoint p (within 2 p false h),
    fun p h => c.writePoint p (within _ p true h)⟩

theorem select_stage {base : Val} {c : Invocation base} {y : Bool} {s : Cpu} (b : BeforeSelect c y s) :
    LinkedReplay (wrapper base) c.authority s (selectedTrace y s) (selectedCPU y s) ∧
      Selected (selectCPU y s) (selectedCPU y s) (finite c.cpu) 12 := by
  have formed := select_entry b
  have p := select_arguments s y b.live
  have checked : checkPacket (if y then 223 else 161) (selectArgs y) = true := by
    cases y
    · exact select_args_code.1
    · exact select_args_code.2
  have data : DataGrants c.authority (selectArgs y) s := by
    cases y <;> exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have setup := walk_local checked (select_straight y) b.pc (b.code .wrapper) (c.rights .wrapper) data formed.live
  have code := setup.keeps_code (c.rights .wrapper) (b.code .wrapper)
  have path := selection_many_replay y formed.pc code (c.rights .wrapper) formed.live (select_regions formed)
    (select_word_access formed) (finite c.cpu) formed.mask formed.count 12 (by decide)
  have pc : (selectCPU y s).rip = s.rip+BitVec.ofNat 64 (if y then 16 else 15) := by
    cases y <;> exact p.1.pc
  have dst : (selectCPU y s).regs.get .rdi = s.regs.get .rbx+BitVec.ofNat 64 (if y then 96 else 0) := by
    cases y
    · exact p.2.1.trans (BitVec.add_zero _).symm
    · exact p.2.1
  have src : (selectCPU y s).regs.get .rsi = s.regs.get .rbx+192#64 := p.2.2.1
  rw [pc,dst,src] at path
  have valid : canonical (base+BitVec.ofNat 64 (selectionSite y)) = true :=
    ((c.rights .wrapper).code (selectionSite y) (by cases y <;> decide +kernel)).1
  rw [← formed.pc] at valid
  exact ⟨setup.append path,many_selected _ (select_regions formed) _ formed.mask formed.count formed.live valid _ (by decide)⟩

end Crypto.BlsPsi2.X86_64.ADX
