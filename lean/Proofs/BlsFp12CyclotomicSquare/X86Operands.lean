import Proofs.BlsFp12CyclotomicSquare.X86Dispatch
import Proofs.BlsFp12CyclotomicSquare.ARMFlow

namespace Crypto.BlsFp12CyclotomicSquare.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

open Crypto.BlsFp12CyclotomicSquare.ARM64 (Step decode2)
open Crypto.BlsFp6Neg (readFp2)
open EthLib.Cryptography.Bls (Fp2)

def read2 (l : Layout) (m : Arm64.Memory) (a : Operand) : Fp2 :=
  decode2 (readFp2 m (a.address l))

structure Context (start curr : Cpu) : Prop where
  modulus : readWords (byteView curr.mem) (pool start).base = modulusWords
  inverse : curr.mem.readSize .q ((pool start).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

theorem operand_read {base : Val} (c : Invocation base) (a : Operand) :
    Read (fp2Region (a.address (layout c.cpu))) c.authority := by
  intro p held
  rw [a.fp2Region_address] at held
  have region := a.inside (valid_layout c) p held
  cases a
  · exact c.readInput p region
  · exact c.readStack p (work_inside c p region)

theorem destination_read {base : Val} (c : Invocation base) (d : Destination) :
    Read (fp2Region (d.address (layout c.cpu))) c.authority := by
  intro p held
  rw [d.fp2Region_address] at held
  have region := d.inside (valid_layout c) p held
  cases d
  · exact c.readResult p region
  · exact c.readStack p (work_inside c p region)

theorem operand_write {base : Val} (c : Invocation base) (d : Destination) :
    Write (fp2Region (d.address (layout c.cpu))) c.authority := by
  intro p held
  rw [d.fp2Region_address] at held
  have region := d.inside (valid_layout c) p held
  cases d
  · exact c.writeResult p region
  · exact c.writeStack p (work_inside c p region)

theorem operand_alias {base : Val} (c : Invocation base) (d : Destination) (a : Operand) :
    d.address (layout c.cpu) = a.address (layout c.cpu) ∨
      (fp2Region (d.address (layout c.cpu))).Disjoint (fp2Region (a.address (layout c.cpu))) := by
  rw [a.fp2Region_address, d.fp2Region_address]
  exact d.same_or_apart (valid_layout c) a

private theorem alignedWork {base : Val} (c : Invocation base) :
    (layout c.cpu).work.toNat % 8 = 0 := by
  change (c.cpu.regs.get .rsp - 824#64).toNat % 8 = 0
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, ← Nat.mod_mod_of_dvd (c.cpu.regs.get .rsp).toNat (by decide : 8 ∣ 16), c.stackAligned]
  decide

private theorem align_slot (p : Val) (n : Nat) (aligned : p.toNat % 8 = 0) :
    (p + BitVec.ofNat 64 (96*n)).toNat % 8 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned]
  omega

theorem operand_aligned {base : Val} (c : Invocation base) (a : Operand) :
    (a.address (layout c.cpu)).toNat % 8 = 0 := by
  cases a
  · exact align_slot _ _ c.inputAligned
  · exact align_slot _ _ (alignedWork c)

theorem destination_aligned {base : Val} (c : Invocation base) (d : Destination) :
    (d.address (layout c.cpu)).toNat % 8 = 0 := by
  cases d
  · exact align_slot _ _ c.resultAligned
  · exact align_slot _ _ (alignedWork c)

theorem nested_stack_aligned {base : Val} (c : Invocation base) {curr : Cpu}
    (sp : curr.regs.get .rsp = (layout c.cpu).work - 8#64) :
    (curr.regs.get .rsp).toNat % 16 = 8 := by
  rw [sp]
  change (c.cpu.regs.get .rsp - 824#64 - 8#64).toNat % 16 = 8
  rw [BitVec.sub_sub]
  change (c.cpu.regs.get .rsp - 832#64).toNat % 16 = 8
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, c.stackAligned]
  decide

def childStack (s : Cpu) := slice (stack s) 0 312
def childLink (s : Cpu) := slice (stack s) 312 8

theorem child_link_eq {base : Val} (c : Invocation base) {s : Cpu}
    (sp : s.regs.get .rsp = (layout c.cpu).work - 8#64) :
    (⟨s.regs.get .rsp, 8⟩ : Region) = childLink c.cpu := by
  change (⟨s.regs.get .rsp, 8⟩ : Region) = ⟨c.cpu.regs.get .rsp - 1144#64 + 312#64, 8⟩
  rw [sp]
  apply congrArg (fun p => Region.mk p 8)
  change c.cpu.regs.get .rsp - 824#64 - 8#64 = _
  bv_omega

theorem child_link_inside {base : Val} (c : Invocation base) (p : Val) :
    (childLink c.cpu).Contains p → (layout c.cpu).child.Contains p := by
  have valid : (layout c.cpu).child.Valid := by
    rw [child_slice]
    exact slice_valid _ _ _ c.stackValid (by change 320 ≤ 1144; decide) (by decide)
  have eq : childLink c.cpu = slice (layout c.cpu).child 312 8 := rfl
  rw [eq]
  exact slice_inside _ _ _ valid (by change 312+8 ≤ 320; decide) (by decide) p

structure ChildResult (start curr out : Cpu) (site : Site) : Prop where
  value : Step (layout start) site (byteView curr.mem) (byteView out.mem)
  returns : out.rip = curr.mem.readSize .q (curr.regs.get .rsp)
  stack : out.regs.get .rsp = curr.regs.get .rsp + 8#64
  live : out.ms = none
  pointers : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = curr.regs.get (Crypto.X86_64.savedReg i)

end Crypto.BlsFp12CyclotomicSquare.X86_64
