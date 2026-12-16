import Proofs.KzgCosetFft.RISCVReg
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 2000
namespace Crypto.Kzg.CosetFft.RISCV64
open Crypto.Kzg.Fft (Request Canonical)

open Crypto.RISCV64 (CPU Addr Reg BorrowAgreement reg_put reg_advance)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_pc enteredFrame_reg enteredFrame_sp)
open Crypto.X25519.Invert.RISCV64 (observations)

variable {base : Addr} {s u out : CPU} {c : Invocation base s} {env : Environment base s}

theorem forward_prepare (c : Invocation base s) (env : Environment base s) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (h : Stable base s u) (cp : Copies s u) (pc : u.pc = base + 44#64)
    (dir : backward s = false) (req : Fft.RISCV64.request u (degree s) (backward s) = args s)
    (data : Canonical (poly s) u.mem (args s).n) :
    ∃ n out, Step env tick m u (forwardTrace base) n out ∧
      Prepared base s out true ∧ SameData (args s) u.mem out.mem := by
  obtain ⟨serial,access⟩ := forward_path c pc h.fixed
  obtain ⟨n,t,step,agree,grants⟩ := move c env tick board view h.fixed serial access
  have carry := forward_carry c h agree grants
  obtain ⟨stable,same⟩ := carry
  have loc : t.pc = shiftBase base := agree.pc.symm
  have inputs := same.inputs c.valid c.inputs data stable.shared
  have a0 : u.reg 10#5 = s.reg 10#5 := congrArg Request.vals req
  have a1 : u.reg 11#5 = s.reg 11#5 := congrArg Request.count req
  have a2 : u.reg 12#5 = s.reg 12#5 := congrArg Request.table req
  have a3 : u.reg 13#5 = s.reg 13#5 := congrArg Request.flag req
  refine ⟨n,t,step,⟨stable,?_,?_⟩,same⟩
  · constructor <;> rw [project agree] <;> simp (config := {decide := true}) [forward_register,firstShiftReady,reg_put,reg_advance,cp.vals,cp.count,cp.roots,cp.flag]
  · refine show ShiftEntry base s t from ⟨loc,stable.stack,?_,?_,?_,inputs,?_,stable.fixed,stable.read,stable.write⟩
    all_goals simp only [Fft.RISCV64.request,project agree]
    all_goals simp (config := {decide := true}) [forward_register,firstShiftReady,reg_put,reg_advance,args,Fft.RISCV64.request,factorRegion,
      dir,a0,a1,a2,a3]


theorem inverse_prepare (c : Invocation base s) (env : Environment base s) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (h : Stable base s u) (cp : Copies s u) (pc : u.pc = base + 70#64)
    (dir : backward s = true) (req : Fft.RISCV64.request u (degree s) (backward s) = args s)
    (data : Canonical (poly s) u.mem (args s).n) :
    ∃ n out, Step env tick m u (inverseTrace base) n out ∧
      Prepared base s out false ∧ SameData (args s) u.mem out.mem := by
  obtain ⟨serial,access⟩ := inverse_path c pc h.fixed
  obtain ⟨n,t,step,agree,grants⟩ := move c env tick board view h.fixed serial access
  have carry := inverse_carry c h agree grants
  obtain ⟨stable,same⟩ := carry
  have loc : t.pc = fftBase base := agree.pc.symm
  have inputs := same.inputs c.valid c.inputs data stable.shared
  have a0 : u.reg 10#5 = s.reg 10#5 := congrArg Request.vals req
  have a1 : u.reg 11#5 = s.reg 11#5 := congrArg Request.count req
  have a2 : u.reg 12#5 = s.reg 12#5 := congrArg Request.table req
  have a3 : u.reg 13#5 = s.reg 13#5 := congrArg Request.flag req
  refine ⟨n,t,step,⟨stable,?_,?_⟩,same⟩
  · constructor <;> rw [project agree] <;> simp (config := {decide := true}) [inverse_register,reg_put,reg_advance,cp.vals,cp.count,cp.roots,cp.flag]
  · refine show Handoff base s t from ⟨loc,stable.stack,?_,inputs,?_,stable.fixed,stable.read,stable.write⟩
    all_goals simp only [Fft.RISCV64.request,project agree]
    all_goals simp (config := {decide := true}) [inverse_register,reg_put,reg_advance,args,Fft.RISCV64.request,factorRegion,
      dir,a0,a1,a2,a3]


theorem transform_prepare (c : Invocation base s) (env : Environment base s) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (h : Stable base s u) (cp : Copies s u) (pc : u.pc = base + 56#64)
    (dir : backward s = false)
    (data : Canonical (poly s) u.mem (args s).n) :
    ∃ n out, Step env tick m u (transformTrace base) n out ∧
      Prepared base s out false ∧ SameData (args s) u.mem out.mem := by
  obtain ⟨serial,access⟩ := transform_path c pc h.fixed
  obtain ⟨n,t,step,agree,grants⟩ := move c env tick board view h.fixed serial access
  have carry := transform_carry c h agree grants
  obtain ⟨stable,same⟩ := carry
  have loc : t.pc = fftBase base := agree.pc.symm
  have inputs := same.inputs c.valid c.inputs data stable.shared
  refine ⟨n,t,step,⟨stable,?_,?_⟩,same⟩
  · constructor <;> rw [project agree] <;> simp (config := {decide := true}) [transform_register,secondFftReady,reg_put,reg_advance,cp.vals,cp.count,cp.roots,cp.flag]
  · refine show Handoff base s t from ⟨loc,stable.stack,?_,inputs,?_,stable.fixed,stable.read,stable.write⟩
    all_goals simp only [Fft.RISCV64.request,project agree]
    all_goals simp (config := {decide := true}) [transform_register,secondFftReady,reg_put,reg_advance,args,Fft.RISCV64.request,factorRegion,
      dir,cp.vals,cp.count,cp.roots,cp.flag]


theorem scale_prepare (c : Invocation base s) (env : Environment base s) (tick : Nat)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m u)
    (h : Stable base s u) (cp : Copies s u) (pc : u.pc = base + 74#64)
    (dir : backward s = true)
    (data : Canonical (poly s) u.mem (args s).n) :
    ∃ n out, Step env tick m u (scaleTrace base) n out ∧
      Prepared base s out true ∧ SameData (args s) u.mem out.mem := by
  obtain ⟨serial,access⟩ := scale_path c pc h.fixed
  obtain ⟨n,t,step,agree,grants⟩ := move c env tick board view h.fixed serial access
  have carry := scale_carry c h agree grants
  obtain ⟨stable,same⟩ := carry
  have loc : t.pc = shiftBase base := agree.pc.symm
  have inputs := same.inputs c.valid c.inputs data stable.shared
  refine ⟨n,t,step,⟨stable,?_,?_⟩,same⟩
  · constructor <;> rw [project agree] <;> simp (config := {decide := true}) [scale_register,secondShiftReady,reg_put,reg_advance,cp.vals,cp.count,cp.roots,cp.flag]
  · refine show ShiftEntry base s t from ⟨loc,stable.stack,?_,?_,?_,inputs,?_,stable.fixed,stable.read,stable.write⟩
    all_goals simp only [Fft.RISCV64.request,project agree]
    all_goals simp (config := {decide := true}) [scale_register,secondShiftReady,reg_put,reg_advance,args,Fft.RISCV64.request,factorRegion,
      dir,cp.vals,cp.count,cp.roots,cp.flag]

end Crypto.Kzg.CosetFft.RISCV64
