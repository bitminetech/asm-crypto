import Proofs.BlsFp6Mul.X86Invocation
import Proofs.BlsFp6Mul.ARMWordValue

namespace Crypto.BlsFp6Mul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsFp6Neg (fp2Region fullRegion readFp2)
open Crypto.BlsFpNeg (modulusWords ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure Context (start curr : Cpu) : Prop where
  modulus : readWords (byteView curr.mem) (pool start).base = modulusWords
  inverse : curr.mem.readSize .q ((pool start).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

structure Located (start curr : Cpu) (site : Site) : Prop where
  pc : curr.rip = (anchor start site.operation.callee).rip
  output : curr.regs.get .rdi = workAddress (layout start) site.output
  first : curr.regs.get .rsi = (Operation.firstArg site.operation).resolve (layout start)
  second : ∀ b, Operation.secondArg site.operation = some b → curr.regs.get .rdx = b.resolve (layout start)
  stack : curr.regs.get .rsp = (layout start).work - 8#64
  returnCanonical : X86.canonical (curr.mem.readSize .q (curr.regs.get .rsp)) = true
  live : curr.ms = none

theorem operand_read {base : Val} (c : Invocation base) (a : Operand) :
    Read (fp2Region (a.resolve (layout c.cpu))) c.authority := by
  intro p h
  have inside := operand_inside (valid_layout c) a p h
  cases a
  · exact c.readLeft p inside
  · exact c.readRight p inside
  · exact c.readStack p (work_inside c p inside)

theorem operand_write {base : Val} (c : Invocation base) (i : Fin 8) :
    Write (fp2Region (workAddress (layout c.cpu) i)) c.authority :=
  fun p h => c.writeStack p (work_inside c p (operand_inside (valid_layout c) (.scratch i) p h))

theorem operand_alias {base : Val} (c : Invocation base) (i : Fin 8) (a : Operand) :
    workAddress (layout c.cpu) i = a.resolve (layout c.cpu) ∨
      (fp2Region (workAddress (layout c.cpu) i)).Disjoint (fp2Region (a.resolve (layout c.cpu))) := by
  cases a with
  | left j =>
    exact .inr (fun p both => (valid_layout c).workLeft p
      ⟨operand_inside (valid_layout c) (.scratch i) p both.1, operand_inside (valid_layout c) (.left j) p both.2⟩)
  | right j =>
    exact .inr (fun p both => (valid_layout c).workRight p
      ⟨operand_inside (valid_layout c) (.scratch i) p both.1, operand_inside (valid_layout c) (.right j) p both.2⟩)
  | scratch j =>
    by_cases h : i = j
    · exact .inl (congrArg (workAddress (layout c.cpu)) h)
    · exact .inr (work_disjoint (valid_layout c) i j h)

theorem operand_aligned {base : Val} (c : Invocation base) (a : Operand) :
    (a.resolve (layout c.cpu)).toNat % 8 = 0 := by
  have alignedWork : (layout c.cpu).work.toNat % 8 = 0 := by
    change (c.cpu.regs.get .rsp - 824#64).toNat % 8 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
      Nat.add_mod, ← Nat.mod_mod_of_dvd (c.cpu.regs.get .rsp).toNat (by decide : 8 ∣ 16), c.stackAligned]
    decide
  have plus (p : Val) (i : Nat) (aligned : p.toNat % 8 = 0) :
      (p + BitVec.ofNat 64 (96*i)).toNat % 8 = 0 := by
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
  change (c.cpu.regs.get .rsp - 824#64 - 8#64).toNat % 16 = 8
  rw [BitVec.sub_sub]
  change (c.cpu.regs.get .rsp - 832#64).toNat % 16 = 8
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, c.stackAligned]
  decide

theorem transferred_code {a : Authority} {scope : BorrowScope} {bytes : List (Array UInt8)} {addr : Val}
    (grants : CodeAuthority bytes addr a)
    (held : ∀ i < Crypto.Keccak256.byteLength bytes, scope.protected (addr + BitVec.ofNat 64 i)) :
    CodeAuthority bytes addr (restrict a scope) :=
  ⟨fun i fits => ⟨(grants.code i fits).1, (grants.code i fits).2, held i fits⟩,
    fun p h w => grants.separate p h.1 w.1⟩

theorem local_read {a : Authority} {scope : BorrowScope} {r : Region}
    (read : Read r a) (held : ∀ p, r.Contains p → scope.protected p) : Read r (restrict a scope) :=
  fun p h => ⟨(read p h).1, (read p h).2, held p h⟩

theorem local_write {a : Authority} {scope : BorrowScope} {r : Region}
    (write : Write r a) (held : ∀ p, r.Contains p → scope.exclusive p) : Write r (restrict a scope) :=
  fun p h => ⟨(write p h).1, (write p h).2, held p h⟩

theorem representative_words (x : BlsFp2Add.Coefficients) :
    BlsFp6MulV.representative x.bytes = x.values := by
  simp only [BlsFp6MulV.representative, BlsFp2Add.Coefficients.bytes, BlsFp2Add.Coefficients.values, ofLE_words]

end Crypto.BlsFp6Mul.X86_64
