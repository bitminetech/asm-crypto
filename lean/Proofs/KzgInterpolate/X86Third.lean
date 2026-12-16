import Proofs.KzgInterpolate.X86Data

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

def fftEntry (profile : Profile) (base : Val) (s : Cpu) :=
  step (fftCall profile) (fftReady profile base s)

def fftTrace (profile : Profile) (base sp : Val) : List Event :=
  [(base + 60#64, move .rdi .rbx, []),
    (base + 63#64, inputPointer .rsi profile.reversalOrderDelta 63, []),
    (base + 70#64, move .rdx .rbp, []),
    (base + 73#64, inputPointer .rcx profile.inverseDelta 73, []),
    (base + 80#64, fftCall profile, [⟨true, sp - 8#64, 8⟩])]

theorem ready_fft_stack (profile : Profile) (base : Val) (s : Cpu) :
    (fftReady profile base s).regs.get .rsp = s.regs.get .rsp := by
  simp only [fftReady, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ GPR.rsp), Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ GPR.rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ GPR.rsp), Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ GPR.rsp)]

set_option maxHeartbeats 1800000 in
theorem fft_trace {profile : Profile} {base : Val} {s : Cpu} (pc : s.rip = base + 60#64) (live : s.ms = none) :
    observations (prepareFft profile ++ [fftCall profile]) s = fftTrace profile base (s.regs.get .rsp) := by
  rw [observations_append, prepare_fft_effect profile base _ pc live]
  have after : observations [fftCall profile] (fftReady profile base s) =
      [(base + 80#64, fftCall profile, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] := by
    change [((fftReady profile base s).rip, fftCall profile,
      [DataAccess.mk true ((fftReady profile base s).regs.get .rsp - 8#64) 8])] = _
    rw [ready_fft_stack]
    change [(s.rip + 20#64, fftCall profile, [DataAccess.mk true (s.regs.get .rsp - 8#64) 8])] = _
    rw [pc, BitVec.add_assoc]
    rfl
  rw [after, prepareFft, fftTrace]
  change [(s.rip, _, []), ((step (move .rdi .rbx) s).rip, _, []),
    ((step (inputPointer .rsi profile.reversalOrderDelta 63) (step (move .rdi .rbx) s)).rip, _, []),
    ((step (move .rdx .rbp) (step (inputPointer .rsi profile.reversalOrderDelta 63) (step (move .rdi .rbx) s))).rip, _, [])] ++ _ = _
  rw [move_effect s .rdi .rbx live]
  rw [input_pointer_effect .rsi base _ _ _ (by simp only [pc, BitVec.add_assoc]; rfl) (by exact live)]
  rw [move_effect _ _ _ (by exact live)]
  simp only [pc, BitVec.add_assoc]
  rfl

theorem Invocation.root_saved_rbp {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    (rootEntry profile base s).regs.get .rbp = s.regs.get .rdx := by
  rw [c.root_entry_exact]
  simp only [rootsReady, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rbp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ GPR.rbp), Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ GPR.rbp),
    Regs.get_set_same]

theorem first_fft {profile : Profile} {base : Val} {s mid : Cpu} (c : Invocation profile base s)
    (target : canonical (fftBase profile base) = true) (pc : mid.rip = base + 60#64) (live : mid.ms = none) :
    fftEntry profile base mid = {(fftReady profile base mid) with
      mem := (fftReady profile base mid).mem.writeSize .q (mid.regs.get .rsp - 8#64) (base + 85#64)
      regs := (fftReady profile base mid).regs.set .rsp (mid.regs.get .rsp - 8#64)
      rip := fftBase profile base} := by
  have site : (fftReady profile base mid).rip = base + 80#64 := by
    change mid.rip + 20#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have active : (fftReady profile base mid).ms = none := by simp only [fftReady, live]
  rw [fftEntry, fftCall, call_effect _ x86FftCall base _ site active target,
    ready_fft_stack, site, BitVec.add_assoc]
  rfl

theorem Invocation.fft_grants {profile : Profile} {base : Val} {s mid : Cpu} (c : Invocation profile base s)
    (pc : mid.rip = base + 60#64) (stack : mid.regs.get .rsp = s.regs.get .rsp - 56#64) (live : mid.ms = none)
    {e : Event} (seen : e ∈ observations (prepareFft profile ++ [fftCall profile]) mid) {a : DataAccess} (member : a ∈ e.2.2) :
    DataPermitted c.authority a := by
  rw [fft_trace pc live, fftTrace] at seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl
  · cases member
  · cases member
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [stack, BitVec.sub_sub]
    change DataPermitted c.authority ⟨true, s.regs.get .rsp - 64#64, 8⟩
    rw [show s.regs.get .rsp - 64#64 = (frame s).base + 328#64 from frame_shifted _ 64 (by decide)]
    exact frame_write c 328 8 (by decide)

open Crypto.X86_64 (Event DataByte MemoryEffect ReportedAccess byteView_read64)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.X86_64.FieldReplay (loaded)


structure FftReady (profile : Profile) (base : Val) (s out : Cpu) : Prop where
  pc : out.rip = fftBase profile base
  live : out.ms = none
  stack : out.regs.get .rsp = childStack s
  dest : out.regs.get .rdi = s.regs.get .rdi
  length : out.regs.get .rsi = (orderRegion profile base).base
  roots : out.regs.get .rdx = s.regs.get .rdx
  flag : out.regs.get .rcx = (inverseFlag profile base).base
  link : out.mem.readSize .q (out.regs.get .rsp) = base + 85#64

structure ThirdCall {profile : Profile} {base : Val} {s mid : Cpu} (c : Invocation profile base s) (env : Environment c)
    (tick : Nat) (trace : List Event) (out : Cpu) : Prop where
  ran : LinkedSchedule (family profile base) c.authority env tick mid trace out
  ready : FftReady profile base s out
  accesses : ∀ e ∈ trace, CallAccess (scope profile base s) (ReportedAccess e.1 e.2.1 e.2.2)
  stable : ∀ p, (scope profile base s).protected p → ¬(childLink s).Contains p → out.mem.read p = mid.mem.read p
  pointers : out.regs.get .rbx = s.regs.get .rdi ∧ out.regs.get .rbp = s.regs.get .rdx ∧
    out.regs.get .r12 = s.regs.get .rsi
  observe : trace = fftTrace profile base (mid.regs.get .rsp)

section
variable {profile : Profile} {base : Val} {s mid entry reversed : Cpu} {c : Invocation profile base s} {env : Environment c}
variable {firstObs rootObs secondObs revObs : List Event} {m : Mem}

variable (first : FirstCall c env firstObs m)
    (root : RootsRun c env firstObs.length m rootObs mid)
    (second : SecondCall (mid := mid) c env (firstObs.length + rootObs.length) secondObs entry)
    (bit : ReversalRun c second.ready env (firstObs.length + rootObs.length + secondObs.length) revObs reversed)

include first root second bit
theorem ReversalRun.arguments :
    reversed.rip = base + 60#64 ∧ reversed.regs.get .rsp = s.regs.get .rsp - 56#64 ∧
    reversed.regs.get .rbx = s.regs.get .rdi ∧ reversed.ms = none := by
  refine ⟨bit.result.abi.link.trans second.ready.link, ?_, ?_, bit.result.abi.live⟩
  · exact (bit.result.abi.stack.trans (congrArg (· + 8#64) second.ready.stack)).trans (by
      dsimp only
      rw [childStack,show (64#64 : Val) = 56#64 + 8#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel])
  · exact (bit.result.abi.saved ⟨0, by decide⟩).trans (second.buffers.1.trans root.middle_arguments.2.2.1)

variable (target : canonical (fftBase profile base) = true)
include target

theorem FirstCall.third :
    LinkedReplay (family profile base) c.authority reversed
      (observations (prepareFft profile ++ [fftCall profile]) reversed) (fftEntry profile base reversed) := by
  obtain ⟨pc, stack, dest, live⟩ := bit.arguments first root second
  have code : Crypto.X86_64.FieldReplay.loaded profile.bytes base reversed := by
    intro j within
    let region := codeRegion profile base
    have listed : region ∈ fixedRegions profile base s := List.mem_cons_of_mem _ List.mem_cons_self
    have hit := caller_region_contains_offset _ (c.fixedValid _ listed) j within
    exact (congrArg UInt8.ofBitVec (first.keep_fixed root second bit listed _ hit)).trans (c.parentCode j within)
  have effect : execute (prepareFft profile ++ [fftCall profile]) reversed = fftEntry profile base reversed := by
    rw [execute_append, prepare_fft_effect profile base reversed pc live]
    rfl
  have active : (fftEntry profile base reversed).ms = none := by
    rw [first_fft c target pc live]
    simp only [fftReady,live]
  rw [← effect]
  exact fragment_replay (fft_checked profile) pc code c.wrapper_code
    (fun _ e _ a => c.fft_grants pc stack live e a) ((congrArg Cpu.ms effect).trans active)

set_option maxHeartbeats 4500000 in
theorem FirstCall.run_third :
    ∃ obs out, ThirdCall (mid := reversed) c env
      (firstObs.length + rootObs.length + secondObs.length + revObs.length) obs out := by
  have arguments := bit.arguments first root second
  have effect := first_fft c target arguments.1 arguments.2.2.2
  have stored : reversed.regs.get .rsp - 8#64 = childStack s := by
    rw [arguments.2.1, childStack, BitVec.sub_sub]
    rfl
  have replay := first.third root second bit target
  obtain ⟨memory, run, held⟩ := replay.scheduled env c.permissions c.wrapper_held (firstObs.length + rootObs.length + secondObs.length + revObs.length)
    reversed.mem (KeepsBorrowed.refl _ _)
  let actual : Cpu := {fftEntry profile base reversed with mem := memory}
  have initial : ({reversed with mem := reversed.mem} : Cpu) = reversed := by cases reversed; rfl
  have scheduled : LinkedSchedule (family profile base) c.authority env (firstObs.length + rootObs.length + secondObs.length + revObs.length) reversed
      (observations (prepareFft profile ++ [fftCall profile]) reversed) actual :=
    Eq.mp (congrArg (fun u : Cpu => LinkedSchedule (family profile base) c.authority env (firstObs.length + rootObs.length + secondObs.length + revObs.length) u
      (observations (prepareFft profile ++ [fftCall profile]) reversed) actual) initial) run
  have pc : actual.rip = fftBase profile base := by change (fftEntry profile base reversed).rip = _; rw [effect]
  have stack : actual.regs.get .rsp = childStack s := by
    change (fftEntry profile base reversed).regs.get .rsp = _
    rw [effect]
    change ((fftReady profile base reversed).regs.set .rsp (reversed.regs.get .rsp - 8#64)).get .rsp = _
    exact (Regs.get_set_same _ _ _).trans stored
  have rbp : reversed.regs.get .rbp = s.regs.get .rdx :=
    (bit.result.abi.saved ⟨1,by decide⟩).trans (second.buffers.2.trans
      ((root.result.saved ⟨1,by decide⟩).trans c.root_saved_rbp))
  have orig : (rootEntry profile base s).regs.get .r12 = s.regs.get .rsi := by
    rw [c.root_entry_exact]
    simp (config := {decide := true}) only [rootsReady,Regs.get_set_ne,Regs.get_set_same]
  have r12 : reversed.regs.get .r12 = s.regs.get .rsi :=
    (bit.result.abi.saved ⟨2,by decide⟩).trans (second.shiftPtr.trans
      ((root.result.saved ⟨2,by decide⟩).trans orig))
  have pointers : actual.regs.get .rbx = s.regs.get .rdi ∧ actual.regs.get .rbp = s.regs.get .rdx ∧
      actual.regs.get .r12 = s.regs.get .rsi := by
    change (fftEntry profile base reversed).regs.get .rbx = _ ∧
      (fftEntry profile base reversed).regs.get .rbp = _ ∧ (fftEntry profile base reversed).regs.get .r12 = _
    rw [effect]
    simp (config := {decide := true}) only [fftReady,Regs.get_set_ne,arguments.2.2.1,rbp,r12,and_self]
  have args : actual.regs.get .rdi = s.regs.get .rdi ∧
      actual.regs.get .rsi = (orderRegion profile base).base ∧
      actual.regs.get .rdx = s.regs.get .rdx ∧ actual.regs.get .rcx = (inverseFlag profile base).base := by
    change (fftEntry profile base reversed).regs.get .rdi = _ ∧
      (fftEntry profile base reversed).regs.get .rsi = _ ∧
      (fftEntry profile base reversed).regs.get .rdx = _ ∧
      (fftEntry profile base reversed).regs.get .rcx = _
    rw [effect]
    simp (config := {decide := true}) only [fftReady,Regs.get_set_ne,Regs.get_set_same,
      arguments.2.2.1,rbp,orderRegion,inverseFlag,and_self]
  have live : actual.ms = none := by
    change (fftEntry profile base reversed).ms = _
    rw [effect]
    simp only [fftReady,arguments.2.2.2]
  have linkValid : (childLink s).Valid := regionSlice_valid _ _ _ c.frame_valid (by change 328 + 8 ≤ 392; decide)
  have link : actual.mem.readSize .q (actual.regs.get .rsp) = base + 85#64 := by
    have same : memory.readSize .q (childStack s) = (fftEntry profile base reversed).mem.readSize .q (childStack s) := by
      rw [byteView_read64, byteView_read64]
      apply read64_eq_of_cells
      intro j
      apply same_cell_of_read
      apply held
      have inside : (childLink s).Contains (childStack s + BitVec.ofNat 64 j.val) := by
        rw [← child_link_base s]
        exact caller_region_contains_offset _ linkValid j.val j.isLt
      exact .inr (.inl (c.link_in_frame _ inside))
    have serial : (fftEntry profile base reversed).mem.readSize .q (childStack s) = base + 85#64 := by
      rw [effect, stored,fftReady]
      change (reversed.mem.writeSize .q (childStack s) (base + 85#64)).readSize .q (childStack s) = _
      exact X86.readSize_writeSize_q _ _ _
    rw [stack]
    exact same.trans serial
  refine ⟨_, actual, scheduled, ⟨pc, live, stack, args.1, args.2.1, args.2.2.1, args.2.2.2, link⟩,
    replay.borrowed_accesses c.permissions, ?_, pointers, fft_trace arguments.1 arguments.2.2.2⟩
  intro p owned outside
  have notWritten : ¬(MemoryEffect.write .q (childStack s) (base + 85#64)).touches p := by
    rintro ⟨j, fit, rfl⟩
    apply outside
    rw [← child_link_base s]
    exact caller_region_contains_offset _ linkValid _ fit
  exact (held p owned).trans (by
    rw [effect, stored,fftReady]
    change ((MemoryEffect.write .q (childStack s) (base + 85#64)).apply reversed.mem).read p = _
    exact (MemoryEffect.write .q (childStack s) (base + 85#64)).frame _ _ notWritten)

end
end Crypto.Kzg.Interpolate.X86_64
