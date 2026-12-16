import Proofs.KzgCosetFft.X86Bridge
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.X86_64
open Crypto.Kzg.Fft (Request Canonical)

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_stack)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)

def prologue (s : Cpu) := enterTrace s.rip (s.regs.get .rsp) (s.regs.get .rcx)

theorem shift_target {profile : Profile} {base : Val} {s : Cpu} {c : Invocation profile base s} (im : ShiftImage c) :
    canonical (shiftBase base) = true := by
  simpa using (im.codeRights.code 0 (by decide +kernel)).1

variable {profile : Profile} {base : Val} {s u out : Cpu} {c : Invocation profile base s} {env : Environment c}

structure Copies (s u : Cpu) : Prop where
  vals : u.regs.get .rbx = s.regs.get .rdi
  count : u.regs.get .rbp = s.regs.get .rsi
  roots : u.regs.get .r12 = s.regs.get .rdx
  flag : u.regs.get .r13 = s.regs.get .rcx

def Gate (profile : Profile) (base : Val) (s u : Cpu) (sh : Bool) :=
  if sh then ShiftEntry profile base s u else Handoff profile base s u

structure Prepared (profile : Profile) (base : Val) (s u : Cpu) (sh : Bool) : Prop where
  stable : Stable profile base s u
  copies : Copies s u
  gate : Gate profile base s u sh

def initialTrace (base : Val) (s : Cpu) :=
  prologue s ++ if backward s then inverseTrace base (s.regs.get .rsp - 56#64) else forwardTrace base (s.regs.get .rsp - 56#64)

def secondTrace (base : Val) (s : Cpu) :=
  if backward s then scaleTrace base (s.regs.get .rsp - 56#64) else transformTrace base (s.regs.get .rsp - 56#64)

theorem dispatch (c : Invocation profile base s) (env : Environment c) :
    ∃ u, Step (c := c) env 0 s (prologue s) u ∧
      Stable profile base s u ∧ Copies s u ∧ SameData (args s) (byteView s.mem) (byteView u.mem) ∧
      u.rip = base + (if backward s then 65#64 else 34#64) ∧
      u.regs.get .rsp = s.regs.get .rsp - 56#64 ∧
      Fft.X86_64.request u (degree s) (backward s) = args s := by

  have serial := c.first
  rw [enter_trace s c.live] at serial
  obtain ⟨m,run,cells⟩ := move c env 0 serial
  have active : (saved s).ms = none := by change (framed s).ms = none; exact c.live
  have test := tested_effect (saved s) (backward s) active
  have mem : (dispatched s (backward s)).mem = (framed s).mem := test.2.1
  rw [mem] at cells
  have regs : (dispatched s (backward s)).regs = (saved s).regs.set .rax (if backward s then 1#64 else 0#64) :=
    test.2.2
  have cp : Copies s (dispatched s (backward s)) := by
    constructor <;> simp (config := {decide := true}) [regs,saved,Regs.get_set_ne]
  have req : Fft.X86_64.request (dispatched s (backward s)) (degree s) (backward s) = args s := by
    simp (config := {decide := true}) [args,Fft.X86_64.request,regs,saved,Regs.get_set_ne,framed_arg]
  have sp : (dispatched s (backward s)).regs.get .rsp = s.regs.get .rsp - 56#64 := by
    simp (config := {decide := true}) [regs,saved,Regs.get_set_ne,framed_stack]
  refine ⟨_,run,⟨test.1,run.platform,?_,?_⟩,⟨cp.vals,cp.count,cp.roots,cp.flag⟩,?_,
    congrArg (· + (if backward s then 65#64 else 34#64)) c.pc,sp,req⟩
  · exact fun p hit => cells p (.inr (.inl (c.outer_saves_inside p hit)))
  · exact fun r l p hit => (cells p (.inl ⟨_,l,hit⟩)).trans (c.outside (fun q => c.frameFixed r l p ⟨q,hit⟩))
  · exact fun p hit => same_cell_of_read ((cells p (.inr (.inr hit))).trans (c.outside (fun q => c.stackPoly p ⟨q,hit⟩)))

theorem forward_prepare (c : Invocation profile base s) (env : Environment c) (tick : Nat)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64) (target : canonical (shiftBase base) = true)
    (h : Stable profile base s u) (cp : Copies s u) (pc : u.rip = base + 34#64)
    (dir : backward s = false) (req : Fft.X86_64.request u (degree s) (backward s) = args s)
    (data : Canonical (poly s) (byteView u.mem) (args s).n) :
    ∃ out, Step (c := c) env tick u (forwardTrace base (s.regs.get .rsp - 56#64)) out ∧
      Prepared profile base s out true ∧ SameData (args s) (byteView u.mem) (byteView out.mem) := by
  have path := forward_path c pc h.live stack target h.fixed
  rw [stack] at path
  obtain ⟨m,step,cells⟩ := move c env tick path
  let t := {forwardEntry base u with mem := m}
  have mem : (forwardEntry base u).mem = u.mem.writeSize .q (childStack s) (base + 46#64) := by
    simp only [forwardEntry,stack,childStack,BitVec.sub_sub]
    rfl
  obtain ⟨stable,same,l⟩ := h.through c step h.live (v := forwardEntry base u) cells _ mem
  have sp : t.regs.get .rsp = childStack s := by
    simp [t,forwardEntry,stack,childStack,BitVec.sub_sub]
  have returnPC : t.mem.readSize .q (t.regs.get .rsp) = base + 46#64 := by rw [sp];exact l
  have inputs := same.inputs c.valid c.inputs data stable.shared
  have a0 : u.regs.get .rdi = s.regs.get .rdi := congrArg Request.vals req
  have a1 : u.regs.get .rsi = s.regs.get .rsi := congrArg Request.count req
  have a2 : u.regs.get .rdx = s.regs.get .rdx := congrArg Request.table req
  have a3 : u.regs.get .rcx = s.regs.get .rcx := congrArg Request.flag req
  refine ⟨t,step,⟨stable,?_,?_⟩,same⟩
  · constructor <;> simp (config := {decide := true}) [t,forwardEntry,firstShiftReady,Regs.get_set_ne,cp.vals,cp.count,cp.roots,cp.flag]
  · refine show ShiftEntry profile base s t from ⟨rfl,sp,?_,?_,?_,inputs,stable.live,?_,stable.fixed⟩
    case refine_4 => rw [dir];exact returnPC
    all_goals simp (config := {decide := true}) [t,forwardEntry,firstShiftReady,Regs.get_set_ne,args,Fft.X86_64.request,factorRegion,
      dir,a0,a1,a2,a3]

theorem inverse_prepare (c : Invocation profile base s) (env : Environment c) (tick : Nat)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64) (target : canonical (fftBase base) = true)
    (h : Stable profile base s u) (cp : Copies s u) (pc : u.rip = base + 65#64)
    (dir : backward s = true) (req : Fft.X86_64.request u (degree s) (backward s) = args s)
    (data : Canonical (poly s) (byteView u.mem) (args s).n) :
    ∃ out, Step (c := c) env tick u (inverseTrace base (s.regs.get .rsp - 56#64)) out ∧
      Prepared profile base s out false ∧ SameData (args s) (byteView u.mem) (byteView out.mem) := by
  have path := inverse_path c pc h.live stack target h.fixed
  rw [stack] at path
  obtain ⟨m,step,cells⟩ := move c env tick path
  let t := {inverseEntry base u with mem := m}
  have mem : (inverseEntry base u).mem = u.mem.writeSize .q (childStack s) (base + 70#64) := by
    simp only [inverseEntry,stack,childStack,BitVec.sub_sub]
    rfl
  obtain ⟨stable,same,l⟩ := h.through c step h.live (v := inverseEntry base u) cells _ mem
  have sp : t.regs.get .rsp = childStack s := by
    simp [t,inverseEntry,stack,childStack,BitVec.sub_sub]
  have returnPC : t.mem.readSize .q (t.regs.get .rsp) = base + 70#64 := by rw [sp];exact l
  have inputs := same.inputs c.valid c.inputs data stable.shared
  have a0 : u.regs.get .rdi = s.regs.get .rdi := congrArg Request.vals req
  have a1 : u.regs.get .rsi = s.regs.get .rsi := congrArg Request.count req
  have a2 : u.regs.get .rdx = s.regs.get .rdx := congrArg Request.table req
  have a3 : u.regs.get .rcx = s.regs.get .rcx := congrArg Request.flag req
  refine ⟨t,step,⟨stable,?_,?_⟩,same⟩
  · constructor <;> simp (config := {decide := true}) [t,inverseEntry,Regs.get_set_ne,cp.vals,cp.count,cp.roots,cp.flag]
  · refine show Handoff profile base s t from ⟨rfl,sp,?_,inputs,stable.live,?_,stable.fixed⟩
    case refine_2 => rw [dir];exact returnPC
    all_goals simp (config := {decide := true}) [t,inverseEntry,Regs.get_set_ne,args,Fft.X86_64.request,factorRegion,
      dir,a0,a1,a2,a3]

theorem transform_prepare (c : Invocation profile base s) (env : Environment c) (tick : Nat)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64) (target : canonical (fftBase base) = true)
    (h : Stable profile base s u) (cp : Copies s u) (pc : u.rip = base + 46#64)
    (dir : backward s = false)
    (data : Canonical (poly s) (byteView u.mem) (args s).n) :
    ∃ out, Step (c := c) env tick u (transformTrace base (s.regs.get .rsp - 56#64)) out ∧
      Prepared profile base s out false ∧ SameData (args s) (byteView u.mem) (byteView out.mem) := by
  have path := transform_path c pc h.live stack target h.fixed
  rw [stack] at path
  obtain ⟨m,step,cells⟩ := move c env tick path
  let t := {transformEntry base u with mem := m}
  have mem : (transformEntry base u).mem = u.mem.writeSize .q (childStack s) (base + 63#64) := by
    simp only [transformEntry,stack,childStack,BitVec.sub_sub]
    rfl
  obtain ⟨stable,same,l⟩ := h.through c step h.live (v := transformEntry base u) cells _ mem
  have sp : t.regs.get .rsp = childStack s := by
    simp [t,transformEntry,stack,childStack,BitVec.sub_sub]
  have returnPC : t.mem.readSize .q (t.regs.get .rsp) = base + 63#64 := by rw [sp];exact l
  have inputs := same.inputs c.valid c.inputs data stable.shared
  refine ⟨t,step,⟨stable,?_,?_⟩,same⟩
  · constructor <;> simp (config := {decide := true}) [t,transformEntry,secondFftReady,Regs.get_set_ne,cp.vals,cp.count,cp.roots,cp.flag]
  · refine show Handoff profile base s t from ⟨rfl,sp,?_,inputs,stable.live,?_,stable.fixed⟩
    case refine_2 => rw [dir];exact returnPC
    all_goals simp (config := {decide := true}) [t,transformEntry,secondFftReady,Regs.get_set_ne,args,Fft.X86_64.request,factorRegion,
      dir,cp.vals,cp.count,cp.roots,cp.flag]

theorem scale_prepare (c : Invocation profile base s) (env : Environment c) (tick : Nat)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64) (target : canonical (shiftBase base) = true)
    (h : Stable profile base s u) (cp : Copies s u) (pc : u.rip = base + 70#64)
    (dir : backward s = true)
    (data : Canonical (poly s) (byteView u.mem) (args s).n) :
    ∃ out, Step (c := c) env tick u (scaleTrace base (s.regs.get .rsp - 56#64)) out ∧
      Prepared profile base s out true ∧ SameData (args s) (byteView u.mem) (byteView out.mem) := by
  have path := scale_path c pc h.live stack target h.fixed
  rw [stack] at path
  obtain ⟨m,step,cells⟩ := move c env tick path
  let t := {scaleEntry base u with mem := m}
  have mem : (scaleEntry base u).mem = u.mem.writeSize .q (childStack s) (base + 88#64) := by
    simp only [scaleEntry,stack,childStack,BitVec.sub_sub]
    rfl
  obtain ⟨stable,same,l⟩ := h.through c step h.live (v := scaleEntry base u) cells _ mem
  have sp : t.regs.get .rsp = childStack s := by
    simp [t,scaleEntry,stack,childStack,BitVec.sub_sub]
  have returnPC : t.mem.readSize .q (t.regs.get .rsp) = base + 88#64 := by rw [sp];exact l
  have inputs := same.inputs c.valid c.inputs data stable.shared
  refine ⟨t,step,⟨stable,?_,?_⟩,same⟩
  · constructor <;> simp (config := {decide := true}) [t,scaleEntry,secondShiftReady,Regs.get_set_ne,cp.vals,cp.count,cp.roots,cp.flag]
  · refine show ShiftEntry profile base s t from ⟨rfl,sp,?_,?_,?_,inputs,stable.live,?_,stable.fixed⟩
    case refine_4 => rw [dir];exact returnPC
    all_goals simp (config := {decide := true}) [t,scaleEntry,secondShiftReady,Regs.get_set_ne,args,Fft.X86_64.request,factorRegion,
      dir,cp.vals,cp.count,cp.roots,cp.flag]

end Crypto.Kzg.CosetFft.X86_64
