import Proofs.KzgCosetFft.X86Fragments
import Proofs.KzgCosetFft.X86Layout
import Proofs.HMACSHA256.X86Frame
import Proofs.KzgFrPow.X86RoundGrants

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace Crypto.Kzg.CosetFft.X86_64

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


open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside stackRegion_slice)

theorem saved_base (s : Cpu) : (outerSaves s).base = savedBase s := by
  unfold outerSaves frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem Invocation.outside {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s)
    {p : Val} (away : ¬(frame s).Contains p) : (framed s).mem.read p = s.mem.read p := by
  have fit : 224 + 48 ≤ (frame s).bytes := by change 272 ≤ 272; decide
  have d := Crypto.ARM64.Imported.caller_outside_delta _ (regionSlice_valid _ _ _ c.frame_valid fit) p
    (fun hit => away (regionSlice_inside _ _ _ c.frame_valid fit _ hit))
  rw [show Crypto.HMACSHA256.regionSlice (frame s) 224 48 = outerSaves s from rfl,saved_base] at d
  exact frame_saved_outside .entry s p d

theorem Invocation.flag_value {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    (framed s).mem.readSize .q (s.regs.get .rcx) = if backward s then 1#64 else 0#64 := by
  rw [byteView_read64]
  refine Eq.trans ?_ c.inputs.direction
  apply read64_eq_of_cells
  intro j
  exact Crypto.Kzg.FrPow.X86_64.same_cell_of_read (c.outside (fun hit => c.frameFixed _ flag_listed _ ⟨hit,
    caller_region_contains_offset _ c.valid.mode j.val j.isLt⟩))

def enterTrace (base sp flag : Val) : List Event :=
  saveEvents base sp saveSlots ++ [(base + 10#64, adjust, []),
    (base + 14#64, move .rbx .rdi, []), (base + 17#64, move .rbp .rsi, []),
    (base + 20#64, move .r12 .rdx, []), (base + 23#64, move .r13 .rcx, []),
    (base + 26#64, readFlag, [⟨false,flag,8⟩]),(base + 29#64,testFlag,[]),(base + 32#64,branch,[])]

theorem test_trace (s : Cpu) (live : s.ms = none) :
    observations [readFlag,testFlag,branch] s =
      [(s.rip,readFlag,[⟨false,s.regs.get .rcx,8⟩]),(s.rip + 3#64,testFlag,[]),(s.rip + 6#64,branch,[])] := by
  simp (config := {decide := true}) (disch := first | rfl | decide | exact live)
    [observations,rangeEvents,readFlag,testFlag,branch,Crypto.HMACSHA256.X86_64.localAccesses,
     Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,Size.bytes,
     step_mov_reg_mem,step_test_reg_reg,BitVec.add_assoc]

theorem enter_trace (s : Cpu) (live : s.ms = none) :
    observations (enterCode ++ [branch]) s = enterTrace s.rip (s.regs.get .rsp) (s.regs.get .rcx) := by
  have split : inverseFrame = saveSlots.map pushInstruction ++ [adjust] := rfl
  have pushed := run_save_registers saveSlots s live
  change execute (saveSlots.map pushInstruction) s = _ at pushed
  have pushedPC : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
    simp only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
    rfl
  have active : (framed s).ms = none := live

  have code : enterCode = savesCode ++ [readFlag,testFlag] := rfl
  have run : (saved s).ms = none := active
  have arg : (saved s).regs.get .rcx = s.regs.get .rcx := by
    simp (config := {decide := true}) [saved,framed_arg,Regs.get_set_ne]
  rw [code,List.append_assoc,observations_append,setup s live,show [readFlag,testFlag] ++ [branch] =
    [readFlag,testFlag,branch] from rfl,test_trace _ run,arg,savesCode,observations_append,
    frame_effect _ live, split, observations_append, push_events _ _ live, pushed, enterTrace]
  have ready : observations [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, move .r13 .rcx] (framed s) =
      [(s.rip + 14#64, move .rbx .rdi, []), (s.rip + 17#64, move .rbp .rsi, []),
      (s.rip + 20#64, move .r12 .rdx, []), (s.rip + 23#64, move .r13 .rcx, [])] := by
    change [((framed s).rip, _, []),
      ((step (move .rbx .rdi) (framed s)).rip, _, []),
      ((step (move .rbp .rsi) (step (move .rbx .rdi) (framed s))).rip, _, []),
      ((step (move .r12 .rdx) (step (move .rbp .rsi) (step (move .rbx .rdi) (framed s)))).rip, _, [])] = _
    rw [move_effect _ .rbx .rdi (by exact active),move_effect _ .rbp .rsi (by exact active),
      move_effect _ .r12 .rdx (by exact active)]
    simp only [framed_pc,BitVec.add_assoc]
    rfl
  rw [ready]
  change ((saveEvents s.rip (s.regs.get .rsp) saveSlots ++ [((saveSlots.foldl saveRegister s).rip, adjust, [])]) ++ _) ++ _ = _
  rw [pushedPC,List.append_assoc,List.append_assoc,show (saved s).rip = s.rip + 26#64 from rfl]
  simp only [BitVec.add_assoc]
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
    (fits : off + width ≤ 272) :
    DataPermitted c.authority ⟨true, (frame s).base + BitVec.ofNat 64 off, width⟩ :=
  region_data c.authority _ c.frame_valid true (fun p h => c.writable p (.inl h)) _ _ fits

theorem frame_shifted (sp : Val) (off : Nat) (inside : off ≤ 272) :
    sp - BitVec.ofNat 64 off = sp - 272#64 + BitVec.ofNat 64 (272 - off) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le (w := 64) 272 off (by omega) inside]
  simp only [BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc, ← BitVec.add_assoc (-272#64), show -272#64 + 272#64 = 0#64 by decide +kernel,
    BitVec.zero_add]

theorem Invocation.enter_grants {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) {e : Event}
    (seen : e ∈ observations (enterCode ++ [branch]) s) {a : DataAccess} (member : a ∈ e.2.2) :
    DataPermitted c.authority a := by
  rw [enter_trace s c.live, enterTrace] at seen
  rcases List.mem_append.mp seen with push | other
  · obtain ⟨i, fits, atStack⟩ := push_offset saveSlots _ _ push member
    change i < 6 at fits
    rw [atStack, frame_shifted (s.regs.get .rsp) (8 * (i + 1)) (by omega)]
    exact frame_write c _ 8 (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at other
    rcases other with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try solve | cases member
    obtain rfl := List.mem_singleton.mp member
    have ok := region_data c.authority _ c.valid.mode false
      (fun p h => c.readable p (.inl ⟨_,flag_listed,h⟩)) 0 8 (by change 0 + 8 ≤ 8;decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at ok
    exact ok

theorem Invocation.wrapper_code {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    CodeAuthority profile.bytes base c.authority := ⟨c.parentExecute.code, c.parentExecute.separate⟩


theorem tested_effect (s : Cpu) (inv : Bool) (live : s.ms = none) :
    (tested s inv).ms = none ∧ (tested s inv).mem = s.mem ∧
    (tested s inv).regs = s.regs.set .rax (if inv then 1#64 else 0#64) := by
  unfold tested testFlag
  dsimp only
  rw [step_test_reg_reg _ _ _ (by exact live)]
  exact ⟨live,rfl,rfl⟩

theorem Invocation.first {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    LinkedReplay (family profile base) c.authority s (observations (enterCode ++ [branch]) s) (dispatched s (backward s)) := by
  have target : canonical (s.rip + 65#64) = true := by
    rw [c.pc]
    exact (c.parentExecute.code 65 (by cases profile <;> decide +kernel)).1
  have steps := dispatch_effect s _ c.live c.flag_value target
  have active : (saved s).ms = none := by change (framed s).ms = none;exact c.live
  have out : (dispatched s (backward s)).ms = none := (tested_effect (saved s) (backward s) active).1
  rw [← steps]
  have pc : s.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  exact fragment_replay (enter_checked profile) pc c.parentCode c.wrapper_code
    (fun _ e _ a => c.enter_grants e a) ((congrArg Cpu.ms steps).trans out)

end Crypto.Kzg.CosetFft.X86_64
