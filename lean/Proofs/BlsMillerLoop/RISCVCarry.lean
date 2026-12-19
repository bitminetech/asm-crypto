import Proofs.BlsMillerLoop.RISCVEnter

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

/-- Values carried by the loop across any child. The return link is
    consumed separately and the caller stack location depends on the ISA. -/
structure Carried (s t : Crypto.RISCV64.CPU) : Prop where
  s9 : t.reg 9 = s.reg 9
  s20 : t.reg 20 = s.reg 20
  s23 : t.reg 23 = s.reg 23
  s18 : t.reg 18 = s.reg 18
  s19 : t.reg 19 = s.reg 19
  s21 : t.reg 21 = s.reg 21
  s22 : t.reg 22 = s.reg 22
  s24 : t.reg 24 = s.reg 24
  s25 : t.reg 25 = s.reg 25
  s3 : t.reg 3 = s.reg 3
  s4 : t.reg 4 = s.reg 4
  s8 : t.reg 8 = s.reg 8
  s26 : t.reg 26 = s.reg 26
  s27 : t.reg 27 = s.reg 27

structure Returned (s t : Crypto.RISCV64.CPU) : Prop where
  kept : Carried s t
  pc : t.pc = s.reg 1
  sp : t.reg 2 = s.reg 2

variable {s t u : Crypto.RISCV64.CPU} {base : Word} {site : Nat} {delta : Int} {len : Word}

theorem Carried.trans (a : Carried s t) (b : Carried t u) : Carried s u :=
  ⟨b.s9.trans a.s9,b.s20.trans a.s20,b.s23.trans a.s23,
    b.s18.trans a.s18,b.s19.trans a.s19,b.s21.trans a.s21,
    b.s22.trans a.s22,b.s24.trans a.s24,b.s25.trans a.s25,
    b.s3.trans a.s3,b.s4.trans a.s4,b.s8.trans a.s8,
    b.s26.trans a.s26,b.s27.trans a.s27⟩

theorem prepared_saved (a : Prepared s t len) : Carried s t :=
  ⟨a.reg0,a.reg1,a.reg2,
    a.reg3,a.reg4,a.reg5,
    a.reg6,a.reg7,a.reg8,
    a.reg9,a.reg10,a.reg11,
    a.reg12,a.reg13⟩

theorem entered_saved : Carried s (entered base site delta s) := by
  constructor <;> simp [entered,Crypto.RISCV64.CPU.reg,Crypto.RISCV64.CPU.put]

theorem resume (p : Prepared s t len) (h : Returned (entered base site delta t) u) :
    Carried s u ∧ u.pc = base + BitVec.ofNat 64 (site+4) ∧
      u.reg 2 = s.reg 2 := by
  refine ⟨((prepared_saved p).trans entered_saved).trans h.kept,h.pc.trans (call_link _ _ _ _),?_⟩
  rw [h.sp,call_sp,p.stack]

theorem returned_double (h : BlsMillerDouble.RISCV64.Outcome s t) : Returned s t :=
  ⟨⟨h.preserved 2,h.preserved 5,h.preserved 8,
    h.preserved 3,h.preserved 4,h.preserved 6,
    h.preserved 7,h.preserved 9,h.preserved 10,
    h.platform.1,h.platform.2,h.preserved 1,
    h.preserved 11,h.preserved 12⟩,
    h.link,h.stack⟩

theorem returned_add (h : BlsMillerAdd.RISCV64.Outcome s t) : Returned s t :=
  ⟨⟨h.preserved 2,h.preserved 5,h.preserved 8,
    h.preserved 3,h.preserved 4,h.preserved 6,
    h.preserved 7,h.preserved 9,h.preserved 10,
    h.platform.1,h.platform.2,h.preserved 1,
    h.preserved 11,h.preserved 12⟩,
    h.link,h.stack⟩

theorem returned_square {c : BlsFp12Square.RISCV64.Invocation base} (h : BlsFp12Square.RISCV64.SerialResult c t) : Returned c.cpu t :=
  ⟨⟨h.regs 9 (by decide),h.regs 20 (by decide),h.regs 23 (by decide),
    h.regs 18 (by decide),h.regs 19 (by decide),h.regs 21 (by decide),
    h.regs 22 (by decide),h.regs 24 (by decide),h.regs 25 (by decide),
    h.regs 3 (by decide),h.regs 4 (by decide),h.regs 8 (by decide),
    h.regs 26 (by decide),h.regs 27 (by decide)⟩,
    h.returns,h.stack⟩

theorem returned_multiply {c : BlsFp12MulLineStandard.RISCV64.Invocation base} (h : BlsFp12MulLineStandard.RISCV64.SerialResult c t) : Returned c.cpu t :=
  ⟨⟨h.regs 9 (by decide),h.regs 20 (by decide),h.regs 23 (by decide),
    h.regs 18 (by decide),h.regs 19 (by decide),h.regs 21 (by decide),
    h.regs 22 (by decide),h.regs 24 (by decide),h.regs 25 (by decide),
    h.regs 3 (by decide),h.regs 4 (by decide),h.regs 8 (by decide),
    h.regs 26 (by decide),h.regs 27 (by decide)⟩,
    h.returns,h.stack⟩

#print axioms Carried.trans
#print axioms prepared_saved
#print axioms entered_saved
#print axioms resume
#print axioms returned_double
#print axioms returned_add
#print axioms returned_square
#print axioms returned_multiply

end Crypto.BlsMillerLoop.RISCV64
