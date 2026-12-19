import Proofs.BlsMillerLoop.ARMEnter

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

/-- Values carried by the loop across any child. The return link is
    consumed separately and the caller stack location depends on the ISA. -/
structure Carried (s t : Arm64.State) : Prop where
  x19 : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)
  x22 : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  x25 : t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25)
  x20 : t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  x21 : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  x23 : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  x24 : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  x26 : t.readReg64 (.gpr 26) = s.readReg64 (.gpr 26)
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  x27 : t.readReg64 (.gpr 27) = s.readReg64 (.gpr 27)
  x28 : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)
  x29 : t.readReg64 (.gpr 29) = s.readReg64 (.gpr 29)
  vregs : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  tpidrEl0 : t.tpidrEl0 = s.tpidrEl0

structure Returned (s t : Arm64.State) : Prop where
  kept : Carried s t
  pc : t.pc = s.readReg64 .lr
  sp : t.sp = s.sp
  live : t.status = .Running

variable {s t u : Arm64.State} {base : Word} {site : Nat} {delta : Int} {len : Word}

theorem Carried.trans (a : Carried s t) (b : Carried t u) : Carried s u :=
  ⟨b.x19.trans a.x19,b.x22.trans a.x22,b.x25.trans a.x25,
    b.x20.trans a.x20,b.x21.trans a.x21,b.x23.trans a.x23,
    b.x24.trans a.x24,b.x26.trans a.x26,b.x18.trans a.x18,
    b.x27.trans a.x27,b.x28.trans a.x28,b.x29.trans a.x29,
    b.vregs.trans a.vregs,b.fpsr.trans a.fpsr,b.tpidrEl0.trans a.tpidrEl0⟩

theorem prepared_saved (a : Prepared s t len) : Carried s t :=
  ⟨a.reg0,a.reg1,a.reg2,
    a.reg3,a.reg4,a.reg5,
    a.reg6,a.reg7,a.reg8,
    a.reg9,a.reg10,a.reg11,
    a.reg12,a.reg13,a.reg14⟩

theorem entered_saved : Carried s (entered base site delta s) := by
  constructor <;> rfl

theorem resume (p : Prepared s t len) (h : Returned (entered base site delta t) u) :
    Carried s u ∧ u.pc = base + BitVec.ofNat 64 (site+4) ∧
      u.sp = s.sp := by
  refine ⟨((prepared_saved p).trans entered_saved).trans h.kept,h.pc.trans (call_link _ _ _ _),?_⟩
  rw [h.sp,call_sp,p.stack]

theorem returned_double (h : BlsMillerDouble.ARM64.Outcome s t) : Returned s t :=
  ⟨⟨h.abi.x18_to_x30 19 (by decide),h.abi.x18_to_x30 22 (by decide),h.abi.x18_to_x30 25 (by decide),
    h.abi.x18_to_x30 20 (by decide),h.abi.x18_to_x30 21 (by decide),h.abi.x18_to_x30 23 (by decide),
    h.abi.x18_to_x30 24 (by decide),h.abi.x18_to_x30 26 (by decide),h.abi.x18_to_x30 18 (by decide),
    h.abi.x18_to_x30 27 (by decide),h.abi.x18_to_x30 28 (by decide),h.abi.x18_to_x30 29 (by decide),
    h.abi.vectors,h.abi.fpsr,h.abi.threadPointer⟩,
    h.link,h.abi.stack,h.live⟩

theorem returned_add (h : BlsMillerAdd.ARM64.Outcome s t) : Returned s t :=
  ⟨⟨h.abi.x18_to_x30 19 (by decide),h.abi.x18_to_x30 22 (by decide),h.abi.x18_to_x30 25 (by decide),
    h.abi.x18_to_x30 20 (by decide),h.abi.x18_to_x30 21 (by decide),h.abi.x18_to_x30 23 (by decide),
    h.abi.x18_to_x30 24 (by decide),h.abi.x18_to_x30 26 (by decide),h.abi.x18_to_x30 18 (by decide),
    h.abi.x18_to_x30 27 (by decide),h.abi.x18_to_x30 28 (by decide),h.abi.x18_to_x30 29 (by decide),
    h.abi.vectors,h.abi.fpsr,h.abi.threadPointer⟩,
    h.link,h.abi.stack,h.live⟩

theorem returned_square {c : BlsFp12Square.ARM64.Invocation base} (h : BlsFp12Square.ARM64.SerialResult c t) : Returned c.cpu t :=
  ⟨⟨h.abi.x18_to_x30 19 (by decide),h.abi.x18_to_x30 22 (by decide),h.abi.x18_to_x30 25 (by decide),
    h.abi.x18_to_x30 20 (by decide),h.abi.x18_to_x30 21 (by decide),h.abi.x18_to_x30 23 (by decide),
    h.abi.x18_to_x30 24 (by decide),h.abi.x18_to_x30 26 (by decide),h.abi.x18_to_x30 18 (by decide),
    h.abi.x18_to_x30 27 (by decide),h.abi.x18_to_x30 28 (by decide),h.abi.x18_to_x30 29 (by decide),
    h.abi.vectors,h.abi.fpsr,h.abi.threadPointer⟩,
    h.returns,h.abi.stack,h.live⟩

theorem returned_multiply {c : BlsFp12MulLineStandard.ARM64.Invocation base} (h : BlsFp12MulLineStandard.ARM64.SerialResult c t) : Returned c.cpu t :=
  ⟨⟨h.abi.x18_to_x30 19 (by decide),h.abi.x18_to_x30 22 (by decide),h.abi.x18_to_x30 25 (by decide),
    h.abi.x18_to_x30 20 (by decide),h.abi.x18_to_x30 21 (by decide),h.abi.x18_to_x30 23 (by decide),
    h.abi.x18_to_x30 24 (by decide),h.abi.x18_to_x30 26 (by decide),h.abi.x18_to_x30 18 (by decide),
    h.abi.x18_to_x30 27 (by decide),h.abi.x18_to_x30 28 (by decide),h.abi.x18_to_x30 29 (by decide),
    h.abi.vectors,h.abi.fpsr,h.abi.threadPointer⟩,
    h.returns,h.abi.stack,h.live⟩

#print axioms Carried.trans
#print axioms prepared_saved
#print axioms entered_saved
#print axioms resume
#print axioms returned_double
#print axioms returned_add
#print axioms returned_square
#print axioms returned_multiply

end Crypto.BlsMillerLoop.ARM64
