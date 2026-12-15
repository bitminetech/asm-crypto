import Proofs.BlsFinalExponentiation.X86Tables
import Proofs.BlsFinalExponentiation.X86Entries

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.X86_64 (Event DataByte byteView read64_write64 savedReg)
open Crypto.BlsFp12CyclotomicPow.X86_64 (byteView_cells)
open Crypto.BlsFp12CyclotomicPow.ARM64 (element_agree)
open Crypto.BlsFp12Mul (isCanonical element coefficient_valid coefficient_inside coefficientAt fp6_bytes_agree)
open Crypto.BlsFp6Neg (readFp6)

variable [FeatureProfile] {l : Layout} {s t u : Cpu} {st : Stage}

def Changed (l : Layout) (p : Val) : Prop :=
  l.child.Contains p ∨ ∃ i : Slot, i ≠ .input ∧ (i.region l).Contains p

structure Frame (l : Layout) (s t : Cpu) : Prop where
  cells : ∀ p, ¬Changed l p → t.mem.read p = s.mem.read p

theorem Frame.trans (x : Frame l s t) (y : Frame l t u) : Frame l s u :=
  ⟨fun p away => (y.cells p away).trans (x.cells p away)⟩

structure LinkWrite (l : Layout) (s t : Cpu) : Prop where
  outside : ∀ p, ¬l.child.Contains p → t.mem.read p = s.mem.read p

theorem LinkWrite.slot (h : LinkWrite l s t) (valid : l.Valid) (i : Slot) :
    ∀ p, (i.region l).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p :=
  fun p hit => byteView_cells (h.outside p (fun x => Slot.child_disjoint valid i p ⟨x,hit⟩))

theorem LinkWrite.elementEq (h : LinkWrite l s t) (valid : l.Valid) (i : Slot) :
    element (byteView t.mem) (i.address l) = element (byteView s.mem) (i.address l) :=
  element_agree (i.valid valid) (h.slot valid i)

theorem LinkWrite.canonical (h : LinkWrite l s t) (valid : l.Valid) (i : Slot)
    (ok : isCanonical (byteView s.mem) (i.address l)) : isCanonical (byteView t.mem) (i.address l) := by
  intro j
  have coeff := fp6_bytes_agree _ _ (coefficient_valid (i.valid valid) j)
    (fun p hit => h.slot valid i p (coefficient_inside (i.valid valid) j p hit))
  change readFp6 (byteView t.mem) (coefficientAt (i.address l) j) = _ at coeff
  rw [coeff]
  exact ok j

theorem LinkWrite.inputs (h : LinkWrite l s t) (valid : l.Valid) {site : Site}
    (ins : site.Inputs l (byteView s.mem)) : site.Inputs l (byteView t.mem) := by
  refine ⟨ins.mutable,ins.separate,h.canonical valid _ ins.canonical,fun i op =>
    ⟨(ins.second i op).1,h.canonical valid i (ins.second i op).2⟩,?_⟩
  intro e op
  rw [h.elementEq valid]
  exact ins.member e op

theorem LinkWrite.effect (h : LinkWrite l s t) (valid : l.Valid) {site : Site}
    (effect : Effect l site (byteView t.mem) (byteView u.mem)) :
    Effect l site (byteView s.mem) (byteView u.mem) := by
  refine ⟨effect.written.trans ?_,fun p x y => (effect.outside p x y).trans (byteView_cells (h.outside p x))⟩
  cases op : site.op <;> simp only [Site.expected,op,h.elementEq valid]

variable {start : Cpu} {a : Authority} {sp : Val}

theorem Resources.advance (r : Resources start a l s)
    (kept : ∀ p, ¬Changed l p → t.mem.read p = s.mem.read p) : Resources start a l t := by
  refine ⟨⟨?_,r.placed.execute⟩,r.code,r.valid,r.table,r.aligned,
    r.data.keep (fun p hit => kept p (fun changed => (r.write p changed).2.1 hit)),
    r.tables,r.inputs,r.area,r.write,r.wx⟩
  intro i j inside
  have hit := caller_region_contains_offset _ (r.code i) j inside
  have same := kept _ (fun changed => (r.write _ changed).2.2 i hit)
  exact (congrArg UInt8.ofBitVec same).trans (r.placed.image i j inside)

structure Cursor (start : Cpu) (a : Authority) (sp : Val) (l : Layout) (off : Nat) (s : Cpu) : Prop where
  pc : s.rip = start.rip + BitVec.ofNat 64 off
  live : s.ms = none
  stack : s.regs.get .rsp = sp
  aligned : (sp - 8#64).toNat % 16 = 8
  available : 3560 ≤ (sp - 8#64).toNat
  child : l.child = ⟨sp - 8#64 - 3560#64,3568⟩
  valid : l.child.Valid
  pointers : Pointers l s
  resources : Resources start a l s
  result : off = 463 → s.regs.get .rax = 0#64

def lane (start : Cpu) (a : Authority) (sp : Val) (l : Layout) (valid : l.Valid) :
    Lane (machine start a) where
  layout := l
  fits := valid
  cursor := Cursor start a sp l
  idle := fun _ => .nil _
  frame := Frame l
  refl := fun _ => ⟨fun _ _ => rfl⟩
  trans := Frame.trans

theorem Cursor.linkEq {off} (h : Cursor start a sp l off s) :
    regionSlice l.child 3560 8 = Region.mk (s.regs.get .rsp - 8#64) 8 := by
  rw [h.stack,h.child]
  simp [regionSlice,BitVec.sub_eq_add_neg,BitVec.add_assoc]

theorem Cursor.linkValid {off} (h : Cursor start a sp l off s) :
    (Region.mk (s.regs.get .rsp - 8#64) 8).Valid := by
  rw [← h.linkEq]
  exact regionSlice_valid _ _ _ h.valid (by rw [h.child])

theorem Cursor.linkInside {off} (h : Cursor start a sp l off s) (p : Val)
    (hit : (Region.mk (s.regs.get .rsp - 8#64) 8).Contains p) : l.child.Contains p :=
  regionSlice_inside _ 3560 8 h.valid (by rw [h.child]) p (by rw [h.linkEq]; exact hit)

theorem Cursor.slot {off} (h : Cursor start a sp l off s) (p : Val)
    (hit : DataByte ⟨true,s.regs.get .rsp - 8#64,8⟩ p) : canonical p = true ∧ a.writable p := by
  obtain ⟨i,fit,rfl⟩ := hit
  exact (h.resources.write _ (.inl (h.linkInside _ (caller_region_contains_offset _ h.linkValid i fit)))).1

theorem Cursor.launch (h : Cursor start a sp l st.start s) (inputs : st.site.Inputs l (byteView s.mem))
    (loc : Located start.rip l st t) (stack : t.regs.get .rsp = s.regs.get .rsp - 8#64)
    (mem : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (start.rip + BitVec.ofNat 64 st.next))
    (fits : st.next ≤ 463) :
    Launch start a l st t ∧ LinkWrite l s t := by
  have frame : LinkWrite l s t := by
    constructor
    intro p away
    rw [mem]
    apply Crypto.HMACSHA256.X86_64.store64_outside
    exact caller_outside_delta _ h.linkValid p (fun hit => away (h.linkInside p hit))
  have ret : t.mem.readSize .q (t.regs.get .rsp) = start.rip + BitVec.ofNat 64 st.next := by
    rw [stack,mem,read64_write64]
  refine ⟨⟨⟨loc,by rw [stack,h.stack,h.child],h.valid,ret⟩,
    h.resources.advance (fun p away => frame.outside p (fun hit => away (.inl hit))),
    frame.inputs h.resources.valid inputs,by rw [stack,h.stack]; exact h.aligned,
    by rw [stack,h.stack]; exact h.available,?_⟩,frame⟩
  rw [ret]
  exact ((h.resources.placed.execute .wrapper).code st.next (Nat.lt_of_le_of_lt fits
    (Nat.lt_of_lt_of_le (by decide : 463 < 468) code_size))).1

end Crypto.BlsFinalExponentiation.X86_64
