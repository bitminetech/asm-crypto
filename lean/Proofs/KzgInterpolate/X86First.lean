import Proofs.KzgInterpolate.X86Fragments
import Proofs.KzgInterpolate.X86Invocation
import Proofs.HMACSHA256.X86Frame
import Proofs.KzgFrPow.X86RoundGrants

set_option autoImplicit false

namespace Crypto.Kzg.Interpolate.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move execute_append move_effect)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister saveEvents rangeEvents run_save_registers)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted pushInstruction call_push_step)
open Crypto.Kzg.FrInverse.X86_64 (inverseFrame framed frame_effect framed_pc framed_stack )
open Crypto.X86_64 (DataByte Event)
open Crypto.Kzg.FrPow.X86_64 (region_data)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.Keccak256 (byteLength)

def rootEntry (profile : Profile) (base : Val) (s : Cpu) := step (rootsCall profile) (rootsReady profile base s)

theorem ready_stack (profile : Profile) (base : Val) (s : Cpu) : (rootsReady profile base s).regs.get .rsp = s.regs.get .rsp - 56#64 := by
  simp only [rootsReady,
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ GPR.rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ GPR.rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ GPR.rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ GPR.rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ GPR.rsp), framed_stack]

theorem ready_live (profile : Profile) (base : Val) (s : Cpu) : (rootsReady profile base s).ms = s.ms := by
  simp only [rootsReady, framed, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister]

private theorem push_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    observations (slots.map pushInstruction) s = saveEvents s.rip (s.regs.get .rsp) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons pair remaining ih =>
    obtain ⟨r,n⟩ := pair
    simp only [List.map_cons, observations, rangeEvents]
    rw [call_push_step _ _ live]
    have running : (saveRegister s (r,n)).ms = none := live
    have rest := ih _ running
    simp only [observations] at rest
    rw [rest]
    have sp : (saveRegister s (r,n)).regs.get .rsp = s.regs.get .rsp - 8#64 := Regs.get_set_same s.regs .rsp _
    rw [sp]
    rfl

private def adjust : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩

def enterTrace (profile : Profile) (base sp : Val) : List Event :=
  saveEvents base sp saveSlots ++ [(base + 10#64, adjust, []),
    (base + 14#64, move .rbx .rdi, []), (base + 17#64, move .r12 .rsi, []),
      (base + 20#64, move .rbp .rdx, []), (base + 23#64, move .rsi .rbp, []),
    (base + 26#64, inputPointer .rdi profile.rootsOrderDelta 26, []),
    (base + 33#64, rootsCall profile, [⟨true, sp - 64#64, 8⟩])]

set_option maxHeartbeats 2000000 in
theorem enter_trace (profile : Profile) (base : Val) (s : Cpu) (pc : s.rip = base) (live : s.ms = none) :
    observations (prepareRoots profile ++ [rootsCall profile]) s = enterTrace profile s.rip (s.regs.get .rsp) := by
  have split : inverseFrame = saveSlots.map pushInstruction ++ [adjust] := rfl
  have pushed := run_save_registers saveSlots s live
  change execute (saveSlots.map pushInstruction) s = _ at pushed
  have pushedPC : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
    simp only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
    rfl
  have active : (framed s).ms = none := live
  have callObs : observations [rootsCall profile] (rootsReady profile base s) =
      [(s.rip + 33#64, rootsCall profile, [⟨true, s.regs.get .rsp - 64#64, 8⟩])] := by
    unfold observations rangeEvents
    change [((rootsReady profile base s).rip, rootsCall profile, [DataAccess.mk true ((rootsReady profile base s).regs.get .rsp - 8#64) 8])] = _
    rw [ready_stack, BitVec.sub_sub]
    rfl
  rw [observations_append, prepare_roots_effect profile base _ pc live, callObs, prepareRoots, observations_append,
    frame_effect _ live, split, observations_append, push_events _ _ live, pushed, enterTrace]
  have ready : observations [move .rbx .rdi, move .r12 .rsi, move .rbp .rdx, move .rsi .rbp, inputPointer .rdi profile.rootsOrderDelta 26] (framed s) =
      [(s.rip + 14#64, move .rbx .rdi, []), (s.rip + 17#64, move .r12 .rsi, []),
      (s.rip + 20#64, move .rbp .rdx, []), (s.rip + 23#64, move .rsi .rbp, []),
        (s.rip + 26#64, inputPointer .rdi profile.rootsOrderDelta 26, [])] := by
    change [((framed s).rip, _, []),
      ((step (move .rbx .rdi) (framed s)).rip, _, []),
      ((step (move .r12 .rsi) (step (move .rbx .rdi) (framed s))).rip, _, []),
      ((step (move .rbp .rdx) (step (move .r12 .rsi) (step (move .rbx .rdi) (framed s)))).rip, _, []),
      ((step (move .rsi .rbp) (step (move .rbp .rdx) (step (move .r12 .rsi) (step (move .rbx .rdi) (framed s))))).rip, _, [])] = _
    rw [move_effect _ .rbx .rdi (by exact active),
      move_effect _ .r12 .rsi (by exact active),
      move_effect _ .rbp .rdx (by exact active),
      move_effect _ .rsi .rbp (by exact active)]
    simp only [framed_pc, BitVec.add_assoc]
    rfl
  rw [ready]
  change ((saveEvents s.rip (s.regs.get .rsp) saveSlots ++ [((saveSlots.foldl saveRegister s).rip, adjust, [])]) ++ _) ++ _ = _
  rw [pushedPC, List.append_assoc, List.append_assoc]
  rfl

private theorem push_offset (slots : List (GPR × Nat)) (pc sp : Val) {e : Event} {a : DataAccess}
    (seen : e ∈ saveEvents pc sp slots) (belongs : a ∈ e.2.2) :
    ∃ i < slots.length, a = ⟨true, sp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ := by
  induction slots generalizing pc sp with
  | nil => simp [saveEvents] at seen
  | cons item tail ih =>
    obtain ⟨register, len⟩ := item
    rw [saveEvents] at seen
    rcases List.mem_cons.mp seen with rfl | later
    · obtain rfl := List.mem_singleton.mp belongs
      exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, fits, whereAt⟩ := ih _ _ later
      refine ⟨i + 1, by simp only [List.length_cons]; omega, ?_⟩
      rw [whereAt, BitVec.sub_sub, ← BitVec.ofNat_add,
        show 8 + 8 * (i + 1) = 8 * (i + 1 + 1) by omega]

theorem frame_write {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) (off width : Nat)
    (fits : off + width ≤ 392) :
    DataPermitted c.authority ⟨true, (frame s).base + BitVec.ofNat 64 off, width⟩ :=
  region_data c.authority _ c.frame_valid true (fun p h => c.writable p (.inl h)) _ _ fits

theorem frame_shifted (sp : Val) (off : Nat) (inside : off ≤ 392) :
    sp - BitVec.ofNat 64 off = sp - 392#64 + BitVec.ofNat 64 (392 - off) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le (w := 64) 392 off (by omega) inside]
  simp only [BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc, ← BitVec.add_assoc (-392#64), show -392#64 + 392#64 = 0#64 by decide +kernel,
    BitVec.zero_add]

theorem Invocation.enter_grants {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) {e : Event}
    (seen : e ∈ observations (prepareRoots profile ++ [rootsCall profile]) s) {a : DataAccess} (member : a ∈ e.2.2) :
    DataPermitted c.authority a := by
  rw [enter_trace profile base s c.pc c.live, enterTrace] at seen
  rcases List.mem_append.mp seen with push | other
  · obtain ⟨i, fits, atStack⟩ := push_offset saveSlots _ _ push member
    change i < 6 at fits
    rw [atStack, frame_shifted (s.regs.get .rsp) (8 * (i + 1)) (by omega)]
    exact frame_write c _ 8 (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at other
    rcases other with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases member
    · cases member
    · cases member
    · cases member
    · cases member
    · cases member
    · obtain rfl := List.mem_singleton.mp member
      rw [show s.regs.get .rsp - 64#64 = (frame s).base + 328#64 from frame_shifted _ 64 (by decide)]
      exact frame_write c 328 8 (by decide)

theorem Invocation.wrapper_code {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    CodeAuthority profile.bytes base c.authority := ⟨c.parentExecute.code, c.parentExecute.separate⟩

theorem Invocation.roots_target {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    canonical (rootsBase profile base) = true := by
  simpa [Crypto.Kzg.RootsOfUnity.Qualified.X86_64.Wrapper.address] using
    ((c.rootsExecute .roots).code 0 (by decide +kernel)).1

theorem Invocation.first {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    LinkedReplay (family profile base) c.authority s (observations (prepareRoots profile ++ [rootsCall profile]) s) (rootEntry profile base s) := by
  have site : (rootsReady profile base s).rip = base + 33#64 := congrArg (· + 33#64) c.pc
  have active : (rootsReady profile base s).ms = none := (ready_live profile base s).trans c.live
  have out : (rootEntry profile base s).ms = none := by rw [rootEntry, rootsCall, call_effect profile.rootsDelta x86RootsCall base _ site active c.roots_target]; exact active
  have steps : execute (prepareRoots profile ++ [rootsCall profile]) s = rootEntry profile base s := by
    rw [execute_append, prepare_roots_effect profile base _ c.pc c.live]
    rfl
  rw [← steps]
  have pc : s.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  exact fragment_replay (roots_checked profile) pc c.parentCode c.wrapper_code
    (fun _ e _ a => c.enter_grants e a) ((congrArg Cpu.ms steps).trans out)

end Crypto.Kzg.Interpolate.X86_64
