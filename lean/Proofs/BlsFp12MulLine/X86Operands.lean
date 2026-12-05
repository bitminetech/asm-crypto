import Proofs.BlsFp12MulLine.X86Dispatch
import Proofs.BlsFp12MulLine.Flow

namespace Crypto.BlsFp12MulLine.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

structure Context (start curr : Cpu) : Prop where
  modulus : readWords (byteView curr.mem) (pool start).base = modulusWords
  inverse : curr.mem.readSize .q ((pool start).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

theorem operand_read {base : Val} (c : Invocation base) (a : Operand) :
    Read (fp2Region (a.address (layout c.cpu))) c.authority := by
  intro p h
  have held := a.inside (valid_layout c) p h
  cases a with
  | line i => exact c.readLine p held
  | writable d =>
    cases d with
    | accumulator i => exact c.readState p held
    | scratch i => exact c.readStack p (work_inside c p held)

theorem operand_write {base : Val} (c : Invocation base) (d : Destination) :
    Write (fp2Region (d.address (layout c.cpu))) c.authority := by
  intro p h
  have held := (Operand.writable d).inside (valid_layout c) p h
  cases d with
  | accumulator i => exact c.writeState p held
  | scratch i => exact c.writeStack p (work_inside c p held)

theorem operand_alias {base : Val} (c : Invocation base) (d : Destination) (a : Operand) :
    d.address (layout c.cpu) = a.address (layout c.cpu) ∨
      (fp2Region (d.address (layout c.cpu))).Disjoint (fp2Region (a.address (layout c.cpu))) := by
  by_cases same : Operand.writable d = a
  · exact .inl (congrArg (Operand.address (layout c.cpu)) same)
  · exact .inr (Operand.disjoint (valid_layout c) _ _ same)

theorem operand_aligned {base : Val} (c : Invocation base) (a : Operand) :
    (a.address (layout c.cpu)).toNat % 8 = 0 := by
  have alignedWork : (layout c.cpu).scratch.toNat % 8 = 0 := by
    change (c.cpu.regs.get .rsp - 1400#64).toNat % 8 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
      Nat.add_mod, ← Nat.mod_mod_of_dvd (c.cpu.regs.get .rsp).toNat (by decide : 8 ∣ 16), c.stackAligned]
    decide
  have plus (p : Val) (n : Nat) (aligned : p.toNat % 8 = 0) :
      (p + BitVec.ofNat 64 (96*n)).toNat % 8 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned]
    omega
  cases a with
  | line i => exact plus _ _ c.lineAligned
  | writable d =>
    cases d with
    | accumulator i => exact plus _ _ c.stateAligned
    | scratch i => exact plus _ _ alignedWork

theorem nested_stack_aligned {base : Val} (c : Invocation base) {curr : Cpu}
    (sp : curr.regs.get .rsp = (layout c.cpu).scratch - 8#64) :
    (curr.regs.get .rsp).toNat % 16 = 8 := by
  rw [sp]
  change (c.cpu.regs.get .rsp - 1400#64 - 8#64).toNat % 16 = 8
  rw [BitVec.sub_sub]
  change (c.cpu.regs.get .rsp - 1408#64).toNat % 16 = 8
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, c.stackAligned]
  decide

def childStack (s : Cpu) := slice (stack s) 0 312
def childLink (s : Cpu) := slice (stack s) 312 8

theorem child_link_eq {base : Val} (c : Invocation base) {s : Cpu}
    (sp : s.regs.get .rsp = (layout c.cpu).scratch - 8#64) :
    (⟨s.regs.get .rsp, 8⟩ : Region) = childLink c.cpu := by
  change (⟨s.regs.get .rsp, 8⟩ : Region) = ⟨c.cpu.regs.get .rsp - 1720#64 + 312#64, 8⟩
  rw [sp]
  apply congrArg (fun p => Region.mk p 8)
  change c.cpu.regs.get .rsp - 1400#64 - 8#64 = _
  bv_omega

theorem child_link_inside {base : Val} (c : Invocation base) (p : Val) :
    (childLink c.cpu).Contains p → (layout c.cpu).child.Contains p := by
  have valid : (layout c.cpu).child.Valid := by
    rw [child_slice]
    exact slice_valid _ _ _ c.stackValid (by change 320 ≤ 1720; decide) (by decide)
  have eq : childLink c.cpu = slice (layout c.cpu).child 312 8 := rfl
  rw [eq]
  exact slice_inside _ _ _ valid (by change 312+8 ≤ 320; decide) (by decide) p

structure ChildResult (start curr out : Cpu) (site : Site) : Prop where
  value : Step (layout start) site (byteView curr.mem) (byteView out.mem)
  returns : out.rip = curr.mem.readSize .q (curr.regs.get .rsp)
  stack : out.regs.get .rsp = curr.regs.get .rsp + 8#64
  live : out.ms = none
  pointers : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = curr.regs.get (Crypto.X86_64.savedReg i)

end Crypto.BlsFp12MulLine.X86_64
