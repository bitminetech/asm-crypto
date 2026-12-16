import Proofs.KzgInterpolate.X86InverseRun
set_option autoImplicit false
set_option maxRecDepth 10000

namespace Crypto.Kzg.Interpolate.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (Event DataByte savedReg ReportedAccess)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (tableArea)
open Crypto.Keccak256 (byteLength)


set_option maxHeartbeats 620000

def invertReady (_p : Profile) (_base : Val) (s : Cpu) : Cpu :=
  {s with
    regs := (s.regs.set .rdi (s.regs.get .r12)).set .rsi (s.regs.get .rbp + 2048#64)
    rip := s.rip + 10#64}

def shiftReady (p : Profile) (base : Val) (s : Cpu) : Cpu :=
  {s with
    regs := ((s.regs.set .rdi (s.regs.get .rbx)).set .rsi
      (inputAddress base p.reversalOrderDelta)).set .rdx (s.regs.get .rbp + 2048#64)
    rip := s.rip + 17#64}

def slotAddress (r : GPR) : Instr := ⟨.lea .q r {base := some .rbp,disp := 2048},7⟩
theorem slot_effect (r : GPR) (s : Cpu) (live : s.ms = none) :
    step (slotAddress r) s =
      {s with
        regs := s.regs.set r (s.regs.get .rbp + 2048#64)
        rip := s.rip + 7#64} := by
  unfold slotAddress
  rw [step_lea _ _ _ live rfl]
  simp [Ea.addr,Ea.offset,Value.writeView_q]
  all_goals rfl

theorem prepare_invert_effect (p : Profile) (base : Val) (s : Cpu)
    (_pc : s.rip = base + 85#64) (live : s.ms = none) :
    execute prepareInvert s = invertReady p base s := by
  change step (slotAddress .rsi) (step (move .rdi .r12) s) = _
  rw [move_effect _ _ _ live,slot_effect _ _ (by exact live)]
  simp (config := {decide := true}) only [invertReady,Regs.get_set_ne,BitVec.add_assoc]
  all_goals rfl

theorem prepare_shift_effect (p : Profile) (base : Val) (s : Cpu)
    (pc : s.rip = base + 100#64) (live : s.ms = none) :
    execute (prepareShift p) s = shiftReady p base s := by
  change step (slotAddress .rdx)
    (step (inputPointer .rsi p.reversalOrderDelta 103) (step (move .rdi .rbx) s)) = _
  rw [move_effect _ _ _ live]
  rw [input_pointer_effect .rsi base _ _ _ (by simp only [pc,BitVec.add_assoc];rfl) (by exact live)]
  rw [slot_effect _ _ (by exact live)]
  simp (config := {decide := true}) only [shiftReady,Regs.get_set_ne,BitVec.add_assoc]
  all_goals rfl
theorem invert_checked (profile : Profile) :
    checkFragment profile 85 (prepareInvert ++ [invertCall profile]) = true := by
  cases profile <;> decide +kernel

def invertEntry (profile : Profile) (base : Val) (s : Cpu) :=
  step (invertCall profile) (invertReady profile base s)

def invertTrace (profile : Profile) (base sp : Val) : List Event :=
  [(base + 85#64, move .rdi .r12, []),
    (base + 88#64, slotAddress .rsi, []),
    (base + 95#64, invertCall profile, [⟨true, sp - 8#64, 8⟩])]

theorem ready_invert_stack (profile : Profile) (base : Val) (s : Cpu) :
    (invertReady profile base s).regs.get .rsp = s.regs.get .rsp := by
  simp (config := {decide := true}) only [invertReady, Regs.get_set_ne]

set_option maxHeartbeats 1800000 in
theorem invert_trace {profile : Profile} {base : Val} {s : Cpu} (pc : s.rip = base + 85#64) (live : s.ms = none) :
    observations (prepareInvert ++ [invertCall profile]) s = invertTrace profile base (s.regs.get .rsp) := by
  rw [observations_append, prepare_invert_effect profile base _ pc live]
  have after : observations [invertCall profile] (invertReady profile base s) =
      [(base + 95#64, invertCall profile, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] := by
    change [((invertReady profile base s).rip, invertCall profile,
      [DataAccess.mk true ((invertReady profile base s).regs.get .rsp - 8#64) 8])] = _
    rw [ready_invert_stack]
    change [(s.rip + 10#64, invertCall profile, [DataAccess.mk true (s.regs.get .rsp - 8#64) 8])] = _
    rw [pc, BitVec.add_assoc]
    rfl
  rw [after, prepareInvert, invertTrace]
  change [(s.rip, _, []), ((step (move .rdi .r12) s).rip, _, [])] ++ _ = _
  rw [move_effect s .rdi .r12 live]
  simp only [pc, BitVec.add_assoc]
  all_goals rfl

theorem first_invert {profile : Profile} {base : Val} {s mid : Cpu} (c : Invocation profile base s)
    (target : canonical (invertBase profile base) = true) (pc : mid.rip = base + 85#64) (live : mid.ms = none) :
    invertEntry profile base mid = {(invertReady profile base mid) with
      mem := (invertReady profile base mid).mem.writeSize .q (mid.regs.get .rsp - 8#64) (base + 100#64)
      regs := (invertReady profile base mid).regs.set .rsp (mid.regs.get .rsp - 8#64)
      rip := invertBase profile base} := by
  have site : (invertReady profile base mid).rip = base + 95#64 := by
    change mid.rip + 10#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have active : (invertReady profile base mid).ms = none := by simp only [invertReady, live]
  rw [invertEntry, invertCall, call_effect _ x86InvertCall base _ site active target,
    ready_invert_stack, site, BitVec.add_assoc]
  rfl

theorem Invocation.invert_grants {profile : Profile} {base : Val} {s mid : Cpu} (c : Invocation profile base s)
    (pc : mid.rip = base + 85#64) (stack : mid.regs.get .rsp = s.regs.get .rsp - 56#64) (live : mid.ms = none)
    {e : Event} (seen : e ∈ observations (prepareInvert ++ [invertCall profile]) mid) {a : DataAccess} (member : a ∈ e.2.2) :
    DataPermitted c.authority a := by
  rw [invert_trace pc live, invertTrace] at seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [stack, BitVec.sub_sub]
    change DataPermitted c.authority ⟨true, s.regs.get .rsp - 64#64, 8⟩
    rw [show s.regs.get .rsp - 64#64 = (frame s).base + 328#64 from frame_shifted _ 64 (by decide)]
    exact frame_write c 328 8 (by decide)

theorem shift_checked (profile : Profile) :
    checkFragment profile 100 (prepareShift profile ++ [shiftCall profile]) = true := by
  cases profile <;> decide +kernel

def shiftEntry (profile : Profile) (base : Val) (s : Cpu) :=
  step (shiftCall profile) (shiftReady profile base s)

def shiftTrace (profile : Profile) (base sp : Val) : List Event :=
  [(base + 100#64, move .rdi .rbx, []),
    (base + 103#64, inputPointer .rsi profile.reversalOrderDelta 103, []),
    (base + 110#64, slotAddress .rdx, []),
    (base + 117#64, shiftCall profile, [⟨true, sp - 8#64, 8⟩])]

theorem ready_shift_stack (profile : Profile) (base : Val) (s : Cpu) :
    (shiftReady profile base s).regs.get .rsp = s.regs.get .rsp := by
  simp (config := {decide := true}) only [shiftReady, Regs.get_set_ne]

set_option maxHeartbeats 1800000 in
theorem shift_trace {profile : Profile} {base : Val} {s : Cpu} (pc : s.rip = base + 100#64) (live : s.ms = none) :
    observations (prepareShift profile ++ [shiftCall profile]) s = shiftTrace profile base (s.regs.get .rsp) := by
  rw [observations_append, prepare_shift_effect profile base _ pc live]
  have after : observations [shiftCall profile] (shiftReady profile base s) =
      [(base + 117#64, shiftCall profile, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] := by
    change [((shiftReady profile base s).rip, shiftCall profile,
      [DataAccess.mk true ((shiftReady profile base s).regs.get .rsp - 8#64) 8])] = _
    rw [ready_shift_stack]
    change [(s.rip + 17#64, shiftCall profile, [DataAccess.mk true (s.regs.get .rsp - 8#64) 8])] = _
    rw [pc, BitVec.add_assoc]
    rfl
  rw [after, prepareShift, shiftTrace]
  change [(s.rip, _, []), ((step (move .rdi .rbx) s).rip, _, []),
    ((step (inputPointer .rsi profile.reversalOrderDelta 103) (step (move .rdi .rbx) s)).rip, _, [])] ++ _ = _
  rw [move_effect s .rdi .rbx live]
  rw [input_pointer_effect .rsi base _ _ _ (by simp only [pc, BitVec.add_assoc]; rfl) (by exact live)]
  simp only [pc, BitVec.add_assoc]
  all_goals rfl

theorem first_shift {profile : Profile} {base : Val} {s mid : Cpu} (c : Invocation profile base s)
    (target : canonical (shiftBase profile base) = true) (pc : mid.rip = base + 100#64) (live : mid.ms = none) :
    shiftEntry profile base mid = {(shiftReady profile base mid) with
      mem := (shiftReady profile base mid).mem.writeSize .q (mid.regs.get .rsp - 8#64) (base + 122#64)
      regs := (shiftReady profile base mid).regs.set .rsp (mid.regs.get .rsp - 8#64)
      rip := shiftBase profile base} := by
  have site : (shiftReady profile base mid).rip = base + 117#64 := by
    change mid.rip + 17#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have active : (shiftReady profile base mid).ms = none := by simp only [shiftReady, live]
  rw [shiftEntry, shiftCall, call_effect _ x86ShiftCall base _ site active target,
    ready_shift_stack, site, BitVec.add_assoc]
  rfl

theorem Invocation.shift_grants {profile : Profile} {base : Val} {s mid : Cpu} (c : Invocation profile base s)
    (pc : mid.rip = base + 100#64) (stack : mid.regs.get .rsp = s.regs.get .rsp - 56#64) (live : mid.ms = none)
    {e : Event} (seen : e ∈ observations (prepareShift profile ++ [shiftCall profile]) mid) {a : DataAccess} (member : a ∈ e.2.2) :
    DataPermitted c.authority a := by
  rw [shift_trace pc live, shiftTrace] at seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  · cases member
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [stack, BitVec.sub_sub]
    change DataPermitted c.authority ⟨true, s.regs.get .rsp - 64#64, 8⟩
    rw [show s.regs.get .rsp - 64#64 = (frame s).base + 328#64 from frame_shifted _ 64 (by decide)]
    exact frame_write c 328 8 (by decide)

end Crypto.Kzg.Interpolate.X86_64
