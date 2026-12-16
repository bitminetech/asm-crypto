import Proofs.KzgCosetFft.X86First

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 15000
set_option maxRecDepth 10000

namespace Crypto.Kzg.CosetFft.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (Event DataByte savedReg ReportedAccess)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (nearCall)
open Crypto.Keccak256 (byteLength)


variable {profile : Profile} {base : Val} {s u : Cpu}

open Crypto.X86_64.FieldReplay (loaded)

theorem Invocation.reload (c : Invocation profile base s)
    (fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p) :
    loaded profile.bytes base u := by
  intro i hi
  have listed : codeRegion profile base ∈ fixedRegions profile base s := by simp [fixedRegions]
  have eq := fixed _ listed _ (caller_region_contains_offset _ (c.fixedValid _ listed) i hi)
  exact (congrArg UInt8.ofBitVec eq).trans (c.parentCode i hi)

def forwardEntry (base : Val) (u : Cpu) := {(firstShiftReady base u) with
    mem := u.mem.writeSize .q (u.regs.get .rsp - 8#64) (base + 46#64)
    regs := (firstShiftReady base u).regs.set .rsp (u.regs.get .rsp - 8#64)
    rip := shiftBase base}
def forwardTrace (base sp : Val) : List Event := [(base + 34#64,inputPointer .rdx x86ForwardFactor 34,[]), (base + 41#64,(nearCall x86ShiftDelta 41),[⟨true, sp - 8#64,8⟩])]

theorem forward_trace (pc : u.rip = base + 34#64) (live : u.ms = none) :
    observations (firstShift ++ [(nearCall x86ShiftDelta 41)]) u = forwardTrace base (u.regs.get .rsp) := by
  rw [observations_append,firstShift_effect base _ pc live]
  have after : observations [(nearCall x86ShiftDelta 41)] (firstShiftReady base u) = [(base + 41#64,(nearCall x86ShiftDelta 41),[⟨true, u.regs.get .rsp - 8#64,8⟩])] := by
    change [(base + 41#64, (nearCall x86ShiftDelta 41),[DataAccess.mk true ((firstShiftReady base u).regs.get .rsp - 8#64) 8])] = _
    simp (config := {decide := true}) [firstShiftReady,Regs.get_set_ne]
  rw [after,firstShift,forwardTrace]
  change [(u.rip, _, [])] ++ _ = _
  simp only [pc,BitVec.add_assoc] <;> rfl

theorem forward_effect (pc : u.rip = base + 34#64) (live : u.ms = none)
    (target : canonical (shiftBase base) = true) :
    execute (firstShift ++ [(nearCall x86ShiftDelta 41)]) u = forwardEntry base u := by
  rw [execute_append,firstShift_effect base u pc live]
  change step (nearCall x86ShiftDelta 41) (firstShiftReady base u) = _
  rw [call_effect _ 41 base (firstShiftReady base u) (by rfl) (by exact live) target]
  simp (config := {decide := true}) [forwardEntry,firstShiftReady,Regs.get_set_ne,pc,BitVec.add_assoc]
  all_goals rfl

theorem forward_path (c : Invocation profile base s) (pc : u.rip = base + 34#64) (live : u.ms = none)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64) (target : canonical (shiftBase base) = true)
    (fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p) :
    LinkedReplay (family profile base) c.authority u (forwardTrace base (u.regs.get .rsp)) (forwardEntry base u) := by
  have endLive : (forwardEntry base u).ms = none := live
  have steps := forward_effect pc live target
  rw [← forward_trace pc live,← steps]
  refine fragment_replay (forward_checked profile) pc (c.reload (u := u) fixed) c.wrapper_code ?_
    ((congrArg Cpu.ms steps).trans endLive)
  intro e seen a member
  rw [forward_trace pc live,forwardTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [stack, BitVec.sub_sub]
    change DataPermitted c.authority ⟨true, s.regs.get .rsp - 64#64, 8⟩
    rw [show s.regs.get .rsp - 64#64 = (frame s).base + 208#64 from frame_shifted _ 64 (by decide)]
    exact frame_write c 208 8 (by decide)

def transformEntry (base : Val) (u : Cpu) := {(secondFftReady base u) with
    mem := u.mem.writeSize .q (u.regs.get .rsp - 8#64) (base + 63#64)
    regs := (secondFftReady base u).regs.set .rsp (u.regs.get .rsp - 8#64)
    rip := fftBase base}
def transformTrace (base sp : Val) : List Event := [(base + 46#64,move .rdi .rbx,[]), (base + 49#64,move .rsi .rbp,[]), (base + 52#64,move .rdx .r12,[]), (base + 55#64,move .rcx .r13,[]), (base + 58#64,(nearCall x86FftDelta 58),[⟨true, sp - 8#64,8⟩])]

theorem transform_trace (pc : u.rip = base + 46#64) (live : u.ms = none) :
    observations (secondFft ++ [(nearCall x86FftDelta 58)]) u = transformTrace base (u.regs.get .rsp) := by
  rw [observations_append,secondFft_effect base _ pc live]
  have after : observations [(nearCall x86FftDelta 58)] (secondFftReady base u) = [(base + 58#64,(nearCall x86FftDelta 58),[⟨true, u.regs.get .rsp - 8#64,8⟩])] := by
    change [(base + 58#64, (nearCall x86FftDelta 58),[DataAccess.mk true ((secondFftReady base u).regs.get .rsp - 8#64) 8])] = _
    simp (config := {decide := true}) [secondFftReady,Regs.get_set_ne]
  rw [after,secondFft,transformTrace]
  change [(u.rip, _, []),((step (move .rdi .rbx) u).rip, _, []),((step (move .rsi .rbp) (step (move .rdi .rbx) u)).rip, _, []),((step (move .rdx .r12) (step (move .rsi .rbp) (step (move .rdi .rbx) u))).rip, _, [])] ++ _ = _
  rw [move_effect _ .rdi .rbx (by exact live)]
  rw [move_effect _ .rsi .rbp (by exact live)]
  rw [move_effect _ .rdx .r12 (by exact live)]
  simp only [pc,BitVec.add_assoc] <;> rfl

theorem transform_effect (pc : u.rip = base + 46#64) (live : u.ms = none)
    (target : canonical (fftBase base) = true) :
    execute (secondFft ++ [(nearCall x86FftDelta 58)]) u = transformEntry base u := by
  rw [execute_append,secondFft_effect base u pc live]
  change step (nearCall x86FftDelta 58) (secondFftReady base u) = _
  rw [call_effect _ 58 base (secondFftReady base u) (by rfl) (by exact live) target]
  simp (config := {decide := true}) [transformEntry,secondFftReady,Regs.get_set_ne,pc,BitVec.add_assoc]
  all_goals rfl

theorem transform_path (c : Invocation profile base s) (pc : u.rip = base + 46#64) (live : u.ms = none)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64) (target : canonical (fftBase base) = true)
    (fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p) :
    LinkedReplay (family profile base) c.authority u (transformTrace base (u.regs.get .rsp)) (transformEntry base u) := by
  have endLive : (transformEntry base u).ms = none := live
  have steps := transform_effect pc live target
  rw [← transform_trace pc live,← steps]
  refine fragment_replay (transform_checked profile) pc (c.reload (u := u) fixed) c.wrapper_code ?_
    ((congrArg Cpu.ms steps).trans endLive)
  intro e seen a member
  rw [transform_trace pc live,transformTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl
  · cases member
  · cases member
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [stack, BitVec.sub_sub]
    change DataPermitted c.authority ⟨true, s.regs.get .rsp - 64#64, 8⟩
    rw [show s.regs.get .rsp - 64#64 = (frame s).base + 208#64 from frame_shifted _ 64 (by decide)]
    exact frame_write c 208 8 (by decide)

def inverseEntry (base : Val) (u : Cpu) := {u with
    mem := u.mem.writeSize .q (u.regs.get .rsp - 8#64) (base + 70#64)
    regs := u.regs.set .rsp (u.regs.get .rsp - 8#64)
    rip := fftBase base}
def inverseTrace (base sp : Val) : List Event := [(base + 65#64,(nearCall x86FftDelta 65),[⟨true, sp - 8#64,8⟩])]

theorem inverse_trace (pc : u.rip = base + 65#64) (live : u.ms = none) :
    observations ([(nearCall x86FftDelta 65)]) u = inverseTrace base (u.regs.get .rsp) := by
  change [(u.rip,(nearCall x86FftDelta 65),[DataAccess.mk true (u.regs.get .rsp - 8#64) 8])] = _
  rw [pc]
  rfl

theorem inverse_effect (pc : u.rip = base + 65#64) (live : u.ms = none)
    (target : canonical (fftBase base) = true) :
    execute ([(nearCall x86FftDelta 65)]) u = inverseEntry base u := by
  change step (nearCall x86FftDelta 65) u = _
  rw [call_effect _ 65 base _ pc live target]
  simp (config := {decide := true}) [inverseEntry,Regs.get_set_ne,pc,BitVec.add_assoc]
  all_goals rfl

theorem inverse_path (c : Invocation profile base s) (pc : u.rip = base + 65#64) (live : u.ms = none)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64) (target : canonical (fftBase base) = true)
    (fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p) :
    LinkedReplay (family profile base) c.authority u (inverseTrace base (u.regs.get .rsp)) (inverseEntry base u) := by
  have endLive : (inverseEntry base u).ms = none := live
  have steps := inverse_effect pc live target
  rw [← inverse_trace pc live,← steps]
  refine fragment_replay (inverse_checked profile) pc (c.reload (u := u) fixed) c.wrapper_code ?_
    ((congrArg Cpu.ms steps).trans endLive)
  intro e seen a member
  rw [inverse_trace pc live,inverseTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl
  · obtain rfl := List.mem_singleton.mp member
    rw [stack, BitVec.sub_sub]
    change DataPermitted c.authority ⟨true, s.regs.get .rsp - 64#64, 8⟩
    rw [show s.regs.get .rsp - 64#64 = (frame s).base + 208#64 from frame_shifted _ 64 (by decide)]
    exact frame_write c 208 8 (by decide)

def scaleEntry (base : Val) (u : Cpu) := {(secondShiftReady base u) with
    mem := u.mem.writeSize .q (u.regs.get .rsp - 8#64) (base + 88#64)
    regs := (secondShiftReady base u).regs.set .rsp (u.regs.get .rsp - 8#64)
    rip := shiftBase base}
def scaleTrace (base sp : Val) : List Event := [(base + 70#64,move .rdi .rbx,[]), (base + 73#64,move .rsi .rbp,[]), (base + 76#64,inputPointer .rdx x86InverseFactor 76,[]), (base + 83#64,(nearCall x86ShiftDelta 83),[⟨true, sp - 8#64,8⟩])]

theorem scale_trace (pc : u.rip = base + 70#64) (live : u.ms = none) :
    observations (secondShift ++ [(nearCall x86ShiftDelta 83)]) u = scaleTrace base (u.regs.get .rsp) := by
  rw [observations_append,secondShift_effect base _ pc live]
  have after : observations [(nearCall x86ShiftDelta 83)] (secondShiftReady base u) = [(base + 83#64,(nearCall x86ShiftDelta 83),[⟨true, u.regs.get .rsp - 8#64,8⟩])] := by
    change [(base + 83#64, (nearCall x86ShiftDelta 83),[DataAccess.mk true ((secondShiftReady base u).regs.get .rsp - 8#64) 8])] = _
    simp (config := {decide := true}) [secondShiftReady,Regs.get_set_ne]
  rw [after,secondShift,scaleTrace]
  change [(u.rip, _, []),((step (move .rdi .rbx) u).rip, _, []),((step (move .rsi .rbp) (step (move .rdi .rbx) u)).rip, _, [])] ++ _ = _
  rw [move_effect _ .rdi .rbx (by exact live)]
  rw [move_effect _ .rsi .rbp (by exact live)]
  simp only [pc,BitVec.add_assoc] <;> rfl

theorem scale_effect (pc : u.rip = base + 70#64) (live : u.ms = none)
    (target : canonical (shiftBase base) = true) :
    execute (secondShift ++ [(nearCall x86ShiftDelta 83)]) u = scaleEntry base u := by
  rw [execute_append,secondShift_effect base u pc live]
  change step (nearCall x86ShiftDelta 83) (secondShiftReady base u) = _
  rw [call_effect _ 83 base (secondShiftReady base u) (by rfl) (by exact live) target]
  simp (config := {decide := true}) [scaleEntry,secondShiftReady,Regs.get_set_ne,pc,BitVec.add_assoc]
  all_goals rfl

theorem scale_path (c : Invocation profile base s) (pc : u.rip = base + 70#64) (live : u.ms = none)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64) (target : canonical (shiftBase base) = true)
    (fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p) :
    LinkedReplay (family profile base) c.authority u (scaleTrace base (u.regs.get .rsp)) (scaleEntry base u) := by
  have endLive : (scaleEntry base u).ms = none := live
  have steps := scale_effect pc live target
  rw [← scale_trace pc live,← steps]
  refine fragment_replay (scale_checked profile) pc (c.reload (u := u) fixed) c.wrapper_code ?_
    ((congrArg Cpu.ms steps).trans endLive)
  intro e seen a member
  rw [scale_trace pc live,scaleTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  · cases member
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [stack, BitVec.sub_sub]
    change DataPermitted c.authority ⟨true, s.regs.get .rsp - 64#64, 8⟩
    rw [show s.regs.get .rsp - 64#64 = (frame s).base + 208#64 from frame_shifted _ 64 (by decide)]
    exact frame_write c 208 8 (by decide)

def jumpEntry (base : Val) (u : Cpu) := {u with
    rip := base + 88#64}
def jumpTrace (base sp : Val) : List Event := [(base + 63#64,skip,[])]

theorem jump_trace (pc : u.rip = base + 63#64) (live : u.ms = none) :
    observations ([skip]) u = jumpTrace base (u.regs.get .rsp) := by
  change [(u.rip,skip,([] : List DataAccess))] = _
  rw [pc]
  rfl

theorem jump_effect (pc : u.rip = base + 63#64) (live : u.ms = none)
    (target : canonical (base + 88#64) = true) :
    execute ([skip]) u = jumpEntry base u := by
  change step skip u = _
  rw [skip,step_jmp_rel _ live (by simpa only [pc,BitVec.add_assoc] using target)]
  simp only [jumpEntry,pc,BitVec.add_assoc]
  rfl

theorem jump_path (c : Invocation profile base s) (pc : u.rip = base + 63#64) (live : u.ms = none)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64) (target : canonical (base + 88#64) = true)
    (fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p) :
    LinkedReplay (family profile base) c.authority u (jumpTrace base (u.regs.get .rsp)) (jumpEntry base u) := by
  have endLive : (jumpEntry base u).ms = none := live
  have steps := jump_effect pc live target
  rw [← jump_trace pc live,← steps]
  refine fragment_replay (jump_checked profile) pc (c.reload (u := u) fixed) c.wrapper_code ?_
    ((congrArg Cpu.ms steps).trans endLive)
  intro e seen a member
  rw [jump_trace pc live,jumpTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl
  · cases member

end Crypto.Kzg.CosetFft.X86_64
