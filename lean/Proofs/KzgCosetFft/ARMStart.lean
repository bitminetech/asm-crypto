import Proofs.KzgCosetFft.ARMFinish
import Proofs.KzgCosetFft.Composition

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
namespace Crypto.Kzg.CosetFft.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation CPUProjection SameCellsOn)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Kzg.Domain.Qualified.ARM64 (schedule_readable schedule_permissions)
open Crypto.Kzg.Fft (Canonical)
open Crypto.ARM64.Linked (LinkedExecution)

variable {base : Word} {s u out : State} {tick : Nat} {env : Environment base s} (c : Invocation base s)

def Gate (base : Word) (s u : State) (sh : Bool) :=
  if sh then ShiftEntry base s u else Handoff base s u

structure Prepared (base : Word) (s u : State) (sh : Bool) : Prop where
  stable : Stable base s u
  copies : Copies s u
  gate : Gate base s u sh

def initialTrace (base : Word) (s : State) :=
  dispatchTrace base s.sp (s.readReg64 .x3) (backward s) ++
  if backward s then inverseTrace base (localStack s) else forwardTrace base (localStack s)

def secondTrace (base : Word) (s : State) :=
  if backward s then scaleTrace base (localStack s) else transformTrace base (localStack s)

def resumePC (base : Word) (inv : Bool) := base + (if inv then 88#64 else 60#64)
def finalPC (base : Word) (inv : Bool) := base + (if inv then 104#64 else 80#64)

theorem Invocation.dispatched (c : Invocation base s) (env : Environment base s) :
    ∃ u, Step env 0 s (dispatchTrace base s.sp (s.readReg64 .x3) (backward s)) u ∧
      Stable base s u ∧ Copies s u ∧ SameData (args s) s.mem u.mem ∧
      u.pc = base + (if backward s then 84#64 else 52#64) ∧
      Fft.ARM64.request u (degree s) (backward s) = args s := by
  have serial := c.first
  rw [dispatch_trace c.pc c.saves _ c.flag_read c.flag_value] at serial
  obtain ⟨out,step,proj,cells⟩ := move env 0 serial c.wrapper_owned
  obtain ⟨pc,stack,live,regs⟩ := project proj
  have copies : Copies s (CosetFft.ARM64.dispatched s (backward s)) := by
    constructor <;> simp (config := {decide := true}) [CosetFft.ARM64.dispatched,saved,Crypto.HMACSHA256.ARM64.enteredState,
      State.writeReg64,State.readReg64,State.setPC,State.setMem,Arm64.RegFile.read,Arm64.RegFile.write,
      Arm64.Reg.x0,Arm64.Reg.x1,Arm64.Reg.x2,Arm64.Reg.x3,Arm64.Reg.x9,Arm64.Reg.x19,Arm64.Reg.x20,
      Arm64.Reg.x21,Arm64.Reg.x22,Arm64.Reg.x29]
  have fixed : FixedCPU s (CosetFft.ARM64.dispatched s (backward s)) := by
    refine ⟨?_,rfl,rfl,rfl⟩
    simp (config := {decide := true}) [CosetFft.ARM64.dispatched,saved,Crypto.HMACSHA256.ARM64.enteredState,
      State.writeReg64,State.readReg64,State.setPC,State.setMem,Arm64.RegFile.read,Arm64.RegFile.write,
      Arm64.Reg.x18,Arm64.Reg.x9,Arm64.Reg.x19,Arm64.Reg.x20,Arm64.Reg.x21,Arm64.Reg.x22,Arm64.Reg.x29]
  refine ⟨out,step,⟨stack,live.trans c.live,fixed.trans (FixedCPU.of_projection proj),?_,?_,?_,?_⟩,
    ⟨(regs _).trans copies.vals,(regs _).trans copies.count,(regs _).trans copies.roots,(regs _).trans copies.flag⟩,?_,?_,?_⟩
  · exact fun p hit => (cells p (.inr (.inl (c.saved_inside p hit)))).symm
  · exact fun r l p hit => (cells p (.inl ⟨_,l,hit⟩)).symm.trans
      (c.outside (fun q => c.stackFixed r l p ⟨q,hit⟩))
  · exact schedule_readable step.path
  · exact schedule_permissions step.path
  · exact fun p hit => (cells p (.inr (.inr hit))).symm.trans (c.outside (fun q => c.stackPoly p ⟨q,hit⟩))
  · exact pc.trans (congrArg (· + (if backward s then 84#64 else 52#64)) c.pc)
  · simp only [Fft.ARM64.request,regs,args]
    simp (config := {decide := true}) [CosetFft.ARM64.dispatched,saved,Crypto.HMACSHA256.ARM64.enteredState,
      State.writeReg64,State.readReg64,State.setPC,State.setMem,Arm64.RegFile.read,Arm64.RegFile.write,
      Arm64.Reg.x0,Arm64.Reg.x1,Arm64.Reg.x2,Arm64.Reg.x3,Arm64.Reg.x9,Arm64.Reg.x19,Arm64.Reg.x20,
      Arm64.Reg.x21,Arm64.Reg.x22,Arm64.Reg.x29]

theorem forward_prepare (c : Invocation base s) (env : Environment base s) (tick : Nat)
    (h : Stable base s u) (cp : Copies s u) (pc : u.pc = base + 52#64)
    (dir : backward s = false) (req : Fft.ARM64.request u (degree s) (backward s) = args s)
    (data : Canonical (poly s) u.mem (args s).n) :
    ∃ out, Step env tick u (forwardTrace base (localStack s)) out ∧
      Prepared base s out true ∧ SameData (args s) u.mem out.mem := by
  have serial := forward_path pc (h.loaded c) h.live
  rw [forward_trace pc,h.stack] at serial
  obtain ⟨out,step,proj,cells⟩ := move env tick serial (forward_owned c _)
  have fixed : FixedCPU u (forwardEntry base u) := by
    refine ⟨?_,rfl,rfl,rfl⟩
    simp (config := {decide := true}) [forwardEntry,firstShiftReady,
      State.setPC,State.writeReg64,State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.lr,
      Arm64.Reg.x18,Arm64.Reg.x0,Arm64.Reg.x1,Arm64.Reg.x2,Arm64.Reg.x3]
  obtain ⟨stable,same⟩ := h.through c step proj cells rfl rfl fixed rfl
  have inputs := SameData.inputs same c.valid c.inputs data stable.shared
  obtain ⟨location,_,_,regs⟩ := project proj
  have a0 : u.readReg64 .x0 = s.readReg64 .x0 := congrArg Fft.Request.vals req
  have a1 : u.readReg64 .x1 = s.readReg64 .x1 := congrArg Fft.Request.count req
  have a2 : u.readReg64 .x2 = s.readReg64 .x2 := congrArg Fft.Request.table req
  have a3 : u.readReg64 .x3 = s.readReg64 .x3 := congrArg Fft.Request.flag req
  refine ⟨_,step,⟨stable,?_,?_⟩,same⟩
  · constructor
    all_goals rw [regs]
    all_goals simp (config := {decide := true}) [forwardEntry,firstShiftReady,
      State.setPC,State.writeReg64,State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.lr,
      Arm64.Reg.x19,Arm64.Reg.x20,Arm64.Reg.x21,Arm64.Reg.x22,Arm64.Reg.x0,Arm64.Reg.x1,Arm64.Reg.x2,Arm64.Reg.x3]
    all_goals first | exact cp.vals | exact cp.count | exact cp.roots | exact cp.flag
  · refine show ShiftEntry base s out from ⟨location,stable.stack,?_,?_,?_,inputs,?_,stable.live,stable.fixed,stable.read,stable.perm⟩
    all_goals rw [regs]
    all_goals try rw [dir]
    all_goals simp (config := {decide := true}) [forwardEntry,firstShiftReady,args,Fft.ARM64.request,factorRegion,
      State.setPC,State.writeReg64,State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.lr,
      Arm64.Reg.x19,Arm64.Reg.x20,Arm64.Reg.x21,Arm64.Reg.x22,Arm64.Reg.x0,Arm64.Reg.x1,Arm64.Reg.x2,Arm64.Reg.x3]
    all_goals first | rfl | exact a0 | exact a1

theorem inverse_prepare (c : Invocation base s) (env : Environment base s) (tick : Nat)
    (h : Stable base s u) (cp : Copies s u) (pc : u.pc = base + 84#64)
    (dir : backward s = true) (req : Fft.ARM64.request u (degree s) (backward s) = args s)
    (data : Canonical (poly s) u.mem (args s).n) :
    ∃ out, Step env tick u (inverseTrace base (localStack s)) out ∧
      Prepared base s out false ∧ SameData (args s) u.mem out.mem := by
  have serial := inverse_path pc (h.loaded c) h.live
  rw [inverse_trace pc,h.stack] at serial
  obtain ⟨out,step,proj,cells⟩ := move env tick serial (inverse_owned c _)
  have fixed : FixedCPU u (inverseEntry base u) := by
    refine ⟨?_,rfl,rfl,rfl⟩
    simp (config := {decide := true}) [inverseEntry,
      State.setPC,State.writeReg64,State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.lr,
      Arm64.Reg.x18,Arm64.Reg.x0,Arm64.Reg.x1,Arm64.Reg.x2,Arm64.Reg.x3]
  obtain ⟨stable,same⟩ := h.through c step proj cells rfl rfl fixed rfl
  have inputs := SameData.inputs same c.valid c.inputs data stable.shared
  obtain ⟨location,_,_,regs⟩ := project proj
  have a0 : u.readReg64 .x0 = s.readReg64 .x0 := congrArg Fft.Request.vals req
  have a1 : u.readReg64 .x1 = s.readReg64 .x1 := congrArg Fft.Request.count req
  have a2 : u.readReg64 .x2 = s.readReg64 .x2 := congrArg Fft.Request.table req
  have a3 : u.readReg64 .x3 = s.readReg64 .x3 := congrArg Fft.Request.flag req
  refine ⟨_,step,⟨stable,?_,?_⟩,same⟩
  · constructor
    all_goals rw [regs]
    all_goals simp (config := {decide := true}) [inverseEntry,
      State.setPC,State.writeReg64,State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.lr,
      Arm64.Reg.x19,Arm64.Reg.x20,Arm64.Reg.x21,Arm64.Reg.x22,Arm64.Reg.x0,Arm64.Reg.x1,Arm64.Reg.x2,Arm64.Reg.x3]
    all_goals first | exact cp.vals | exact cp.count | exact cp.roots | exact cp.flag
  · refine show Handoff base s out from ⟨location,stable.stack,?_,inputs,?_,stable.live,stable.fixed,stable.read,stable.perm⟩
    all_goals simp only [Fft.ARM64.request,regs,dir,args]
    all_goals simp (config := {decide := true}) [inverseEntry,args,Fft.ARM64.request,factorRegion,
      State.setPC,State.writeReg64,State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.lr,
      Arm64.Reg.x19,Arm64.Reg.x20,Arm64.Reg.x21,Arm64.Reg.x22,Arm64.Reg.x0,Arm64.Reg.x1,Arm64.Reg.x2,Arm64.Reg.x3]
    all_goals first | rfl | exact ⟨a0,a1,a2,a3⟩

theorem transform_prepare (c : Invocation base s) (env : Environment base s) (tick : Nat)
    (h : Stable base s u) (cp : Copies s u) (pc : u.pc = base + 60#64)
    (dir : backward s = false)
    (data : Canonical (poly s) u.mem (args s).n) :
    ∃ out, Step env tick u (transformTrace base (localStack s)) out ∧
      Prepared base s out false ∧ SameData (args s) u.mem out.mem := by
  have serial := transform_path pc (h.loaded c) h.live
  rw [transform_trace pc,h.stack] at serial
  obtain ⟨out,step,proj,cells⟩ := move env tick serial (transform_owned c _)
  have fixed : FixedCPU u (transformEntry base u) := by
    refine ⟨?_,rfl,rfl,rfl⟩
    simp (config := {decide := true}) [transformEntry,secondFftReady,
      State.setPC,State.writeReg64,State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.lr,
      Arm64.Reg.x18,Arm64.Reg.x0,Arm64.Reg.x1,Arm64.Reg.x2,Arm64.Reg.x3]
  obtain ⟨stable,same⟩ := h.through c step proj cells rfl rfl fixed rfl
  have inputs := SameData.inputs same c.valid c.inputs data stable.shared
  obtain ⟨location,_,_,regs⟩ := project proj
  refine ⟨_,step,⟨stable,?_,?_⟩,same⟩
  · constructor
    all_goals rw [regs]
    all_goals simp (config := {decide := true}) [transformEntry,secondFftReady,
      State.setPC,State.writeReg64,State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.lr,
      Arm64.Reg.x19,Arm64.Reg.x20,Arm64.Reg.x21,Arm64.Reg.x22,Arm64.Reg.x0,Arm64.Reg.x1,Arm64.Reg.x2,Arm64.Reg.x3]
    all_goals first | exact cp.vals | exact cp.count | exact cp.roots | exact cp.flag
  · refine show Handoff base s out from ⟨location,stable.stack,?_,inputs,?_,stable.live,stable.fixed,stable.read,stable.perm⟩
    all_goals simp only [Fft.ARM64.request,regs,dir,args]
    all_goals simp (config := {decide := true}) [transformEntry,secondFftReady,args,Fft.ARM64.request,factorRegion,
      State.setPC,State.writeReg64,State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.lr,
      Arm64.Reg.x19,Arm64.Reg.x20,Arm64.Reg.x21,Arm64.Reg.x22,Arm64.Reg.x0,Arm64.Reg.x1,Arm64.Reg.x2,Arm64.Reg.x3]
    all_goals first | rfl | exact cp.vals | exact cp.count | exact ⟨cp.vals,cp.count,cp.roots,cp.flag⟩

theorem scale_prepare (c : Invocation base s) (env : Environment base s) (tick : Nat)
    (h : Stable base s u) (cp : Copies s u) (pc : u.pc = base + 88#64)
    (dir : backward s = true)
    (data : Canonical (poly s) u.mem (args s).n) :
    ∃ out, Step env tick u (scaleTrace base (localStack s)) out ∧
      Prepared base s out true ∧ SameData (args s) u.mem out.mem := by
  have serial := scale_path pc (h.loaded c) h.live
  rw [scale_trace pc,h.stack] at serial
  obtain ⟨out,step,proj,cells⟩ := move env tick serial (scale_owned c _)
  have fixed : FixedCPU u (scaleEntry base u) := by
    refine ⟨?_,rfl,rfl,rfl⟩
    simp (config := {decide := true}) [scaleEntry,secondShiftReady,
      State.setPC,State.writeReg64,State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.lr,
      Arm64.Reg.x18,Arm64.Reg.x0,Arm64.Reg.x1,Arm64.Reg.x2,Arm64.Reg.x3]
  obtain ⟨stable,same⟩ := h.through c step proj cells rfl rfl fixed rfl
  have inputs := SameData.inputs same c.valid c.inputs data stable.shared
  obtain ⟨location,_,_,regs⟩ := project proj
  refine ⟨_,step,⟨stable,?_,?_⟩,same⟩
  · constructor
    all_goals rw [regs]
    all_goals simp (config := {decide := true}) [scaleEntry,secondShiftReady,
      State.setPC,State.writeReg64,State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.lr,
      Arm64.Reg.x19,Arm64.Reg.x20,Arm64.Reg.x21,Arm64.Reg.x22,Arm64.Reg.x0,Arm64.Reg.x1,Arm64.Reg.x2,Arm64.Reg.x3]
    all_goals first | exact cp.vals | exact cp.count | exact cp.roots | exact cp.flag
  · refine show ShiftEntry base s out from ⟨location,stable.stack,?_,?_,?_,inputs,?_,stable.live,stable.fixed,stable.read,stable.perm⟩
    all_goals rw [regs]
    all_goals try rw [dir]
    all_goals simp (config := {decide := true}) [scaleEntry,secondShiftReady,args,Fft.ARM64.request,factorRegion,
      State.setPC,State.writeReg64,State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.lr,
      Arm64.Reg.x19,Arm64.Reg.x20,Arm64.Reg.x21,Arm64.Reg.x22,Arm64.Reg.x0,Arm64.Reg.x1,Arm64.Reg.x2,Arm64.Reg.x3]
    all_goals first | rfl | exact cp.vals | exact cp.count | exact ⟨cp.vals,cp.count,cp.roots,cp.flag⟩

end Crypto.Kzg.CosetFft.ARM64
