import Proofs.BlsMillerLoop.X86Enter

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

/-- Values carried by the loop across any child. The return link is
    consumed separately and the caller stack location depends on the ISA. -/
structure Carried (s t : X86.Cpu) : Prop where
  rbx : t.regs.get .rbx = s.regs.get .rbx
  r13 : t.regs.get .r13 = s.regs.get .r13
  r15 : t.regs.get .r15 = s.regs.get .r15
  rbp : t.regs.get .rbp = s.regs.get .rbp
  r12 : t.regs.get .r12 = s.regs.get .r12
  r14 : t.regs.get .r14 = s.regs.get .r14

structure Returned (s t : X86.Cpu) : Prop where
  kept : Carried s t
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  sp : t.regs.get .rsp = s.regs.get .rsp + 8#64
  live : t.ms = none

variable {s t u : X86.Cpu} {base : Word} {site : Nat} {delta : Int} {len : Word}

theorem Carried.trans (a : Carried s t) (b : Carried t u) : Carried s u :=
  ⟨b.rbx.trans a.rbx,b.r13.trans a.r13,b.r15.trans a.r15,
    b.rbp.trans a.rbp,b.r12.trans a.r12,b.r14.trans a.r14⟩

theorem prepared_saved (a : Prepared s t len) : Carried s t :=
  ⟨a.reg0,a.reg1,a.reg2,
    a.reg3,a.reg4,a.reg5⟩

theorem entered_saved : Carried s (entered base site delta s) := by
  constructor <;> rfl

theorem resume (p : Prepared s t len) (h : Returned (entered base site delta t) u) :
    Carried s u ∧ u.rip = base + BitVec.ofNat 64 (site+5) ∧
      u.regs.get .rsp = s.regs.get .rsp := by
  refine ⟨((prepared_saved p).trans entered_saved).trans h.kept,h.pc.trans (call_link _ _ _ _),?_⟩
  rw [h.sp,call_sp,p.stack,BitVec.sub_add_cancel]

theorem returned_double (h : BlsMillerDouble.X86_64.Outcome s t) : Returned s t :=
  ⟨⟨h.saved 0,h.saved 3,h.saved 5,
    h.saved 1,h.saved 2,h.saved 4⟩,
    h.link,h.stack,h.live⟩

theorem returned_add (h : BlsMillerAdd.X86_64.Outcome s t) : Returned s t :=
  ⟨⟨h.saved 0,h.saved 3,h.saved 5,
    h.saved 1,h.saved 2,h.saved 4⟩,
    h.link,h.stack,h.live⟩

theorem returned_square [BlsFp12Square.X86_64.FeatureProfile] {c : BlsFp12Square.X86_64.Invocation base} (h : BlsFp12Square.X86_64.SerialResult c t) : Returned c.cpu t :=
  ⟨⟨h.saved 0,h.saved 3,h.saved 5,
    h.saved 1,h.saved 2,h.saved 4⟩,
    h.returns,h.stack,h.live⟩

theorem returned_multiply [BlsFp12MulLineStandard.X86_64.FeatureProfile] {c : BlsFp12MulLineStandard.X86_64.Invocation base} (h : BlsFp12MulLineStandard.X86_64.SerialResult c t) : Returned c.cpu t :=
  ⟨⟨h.saved 0,h.saved 3,h.saved 5,
    h.saved 1,h.saved 2,h.saved 4⟩,
    h.returns,h.stack,h.live⟩

#print axioms Carried.trans
#print axioms prepared_saved
#print axioms entered_saved
#print axioms resume
#print axioms returned_double
#print axioms returned_add
#print axioms returned_square
#print axioms returned_multiply

end Crypto.BlsMillerLoop.X86_64
