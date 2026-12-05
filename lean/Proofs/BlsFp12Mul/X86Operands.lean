import Proofs.BlsFp12Mul.X86Dispatch
import Proofs.BlsFp12Mul.Values
import Proofs.X86_64.Entry

namespace Crypto.BlsFp12Mul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp6Neg (fullRegion)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

structure Context (start curr : Cpu) : Prop where
  modulus : readWords (byteView curr.mem) (pool start).base = modulusWords
  inverse : curr.mem.readSize .q ((pool start).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

theorem operand_read {base : Val} (c : Invocation base) (a : Operand) :
    Read (fullRegion (a.address (layout c.cpu))) c.authority := by
  intro p h
  cases a with
  | left i => exact c.readLeft p (coefficient_inside c.leftValid i p h)
  | right i => exact c.readRight p (coefficient_inside c.rightValid i p h)
  | scratch i => exact c.readStack p (work_inside c p (Crypto.BlsFp12Mul.work_inside (valid_layout c) i p h))

theorem operand_write {base : Val} (c : Invocation base) (i : Fin 4) :
    Write (fullRegion (workAt (layout c.cpu) i)) c.authority :=
  fun p h => c.writeStack p (work_inside c p (Crypto.BlsFp12Mul.work_inside (valid_layout c) i p h))

theorem operand_alias {base : Val} (c : Invocation base) (i : Fin 4) (a : Operand) :
    workAt (layout c.cpu) i = a.address (layout c.cpu) ∨
      (fullRegion (workAt (layout c.cpu) i)).Disjoint (fullRegion (a.address (layout c.cpu))) := by
  have localWork (p : Val) (h : (fullRegion (workAt (layout c.cpu) i)).Contains p) :=
    Crypto.BlsFp12Mul.work_inside (valid_layout c) i p h
  cases a with
  | left j => exact .inr (fun p h =>
    (valid_layout c).workLeft p ⟨localWork p h.1, coefficient_inside c.leftValid j p h.2⟩)
  | right j => exact .inr (fun p h =>
    (valid_layout c).workRight p ⟨localWork p h.1, coefficient_inside c.rightValid j p h.2⟩)
  | scratch j =>
    by_cases h : i = j
    · exact .inl (congrArg (workAt (layout c.cpu)) h)
    · exact .inr (work_disjoint (valid_layout c) i j h)

theorem child_operand {base : Val} (c : Invocation base) (a : Operand) :
    (layout c.cpu).child.Disjoint (fullRegion (a.address (layout c.cpu))) := by
  intro p ⟨child, input⟩
  cases a with
  | left i => exact (valid_layout c).childLeft p ⟨child, coefficient_inside c.leftValid i p input⟩
  | right i => exact (valid_layout c).childRight p ⟨child, coefficient_inside c.rightValid i p input⟩
  | scratch i =>
    exact (valid_layout c).childWork p ⟨child, Crypto.BlsFp12Mul.work_inside (valid_layout c) i p input⟩

theorem operand_aligned {base : Val} (c : Invocation base) (a : Operand) :
    (a.address (layout c.cpu)).toNat % 8 = 0 := by
  have alignedWork : (layout c.cpu).work.toNat % 8 = 0 := by
    change (c.cpu.regs.get .rsp - 1208#64).toNat % 8 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
      Nat.add_mod, ← Nat.mod_mod_of_dvd (c.cpu.regs.get .rsp).toNat (by decide : 8 ∣ 16), c.stackAligned]
    decide
  have plus (p : Val) (i : Nat) (aligned : p.toNat % 8 = 0) :
      (p + BitVec.ofNat 64 (288*i)).toNat % 8 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned]
    omega
  cases a
  · exact plus _ _ c.leftAligned
  · exact plus _ _ c.rightAligned
  · exact plus _ _ alignedWork

theorem nested_stack_aligned {base : Val} (c : Invocation base) {curr : Cpu}
    (sp : curr.regs.get .rsp = (layout c.cpu).work - 8#64) :
    (curr.regs.get .rsp).toNat % 16 = 8 := by
  rw [sp]
  change (c.cpu.regs.get .rsp - 1208#64 - 8#64).toNat % 16 = 8
  rw [BitVec.sub_sub]
  change (c.cpu.regs.get .rsp - 1216#64).toNat % 16 = 8
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, c.stackAligned]
  decide

def childStack (s : Cpu) := slice (stack s) 0 1144
def childLink (s : Cpu) := slice (stack s) 1144 8

theorem child_link_eq {base : Val} (c : Invocation base) {s : Cpu}
    (sp : s.regs.get .rsp = (layout c.cpu).work - 8#64) :
    (⟨s.regs.get .rsp, 8⟩ : Region) = childLink c.cpu := by
  change (⟨s.regs.get .rsp, 8⟩ : Region) = ⟨c.cpu.regs.get .rsp - 2360#64 + 1144#64, 8⟩
  rw [sp]
  apply congrArg (fun p => Region.mk p 8)
  change c.cpu.regs.get .rsp - 1208#64 - 8#64 = _
  bv_omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem child_link_inside {base : Val} (c : Invocation base) (p : Val) :
    (childLink c.cpu).Contains p → (layout c.cpu).child.Contains p := by
  have valid : (layout c.cpu).child.Valid := by
    rw [child_slice]
    exact slice_valid _ _ _ c.stackValid (by change 1152 ≤ 2360; decide) (by decide)
  have eq : childLink c.cpu = slice (layout c.cpu).child 1144 8 := rfl
  rw [eq]
  exact slice_inside _ _ _ valid (by change 1144+8 ≤ 1152; decide) (by decide) p

structure ChildResult (start curr out : Cpu) (site : Site) : Prop where
  value : Step (layout start) site (byteView curr.mem) (byteView out.mem)
  returns : out.rip = curr.mem.readSize .q (curr.regs.get .rsp)
  stack : out.regs.get .rsp = curr.regs.get .rsp + 8#64
  live : out.ms = none
  pointers : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = curr.regs.get (Crypto.X86_64.savedReg i)

end Crypto.BlsFp12Mul.X86_64
