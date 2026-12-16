import Proofs.KzgExtendedCells.X86Start
import Proofs.KzgExtendedCells.X86Layout
import Proofs.HMACSHA256.X86Frame
import Proofs.KzgFrPow.X86RoundGrants

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace Crypto.Kzg.ExtendedCells.X86_64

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


def enterTrace (base sp : Val) : List Event :=
  saveEvents base sp saveSlots ++ [(base + 10#64,adjust,[]),
    (base + 14#64,move .rbx .rsi,[]),(base + 17#64,move .rbp .rdx,[]),
    (base + 20#64,move .r12 .rcx,[]),(base + 23#64,⟨.bin .xor .d (.reg .rcx) (.reg .rcx),2⟩,[]),
    (base + 25#64,⟨.mov .d (.reg .rax) (.imm 131072),5⟩,[])]

theorem enter_trace (s : Cpu) (live : s.ms = none) :
    observations enterCode s = enterTrace s.rip (s.regs.get .rsp) := by
  have split : inverseFrame = saveSlots.map pushInstruction ++ [adjust] := rfl
  have pushed := run_save_registers saveSlots s live
  change execute (saveSlots.map pushInstruction) s = _ at pushed
  have pushedPC : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
    simp only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
    rfl
  have active : (framed s).ms = none := live


  rw [enterCode,observations_append,frame_effect _ live,split,observations_append,push_events _ _ live,pushed,enterTrace]
  change (saveEvents s.rip (s.regs.get .rsp) saveSlots ++ [((saveSlots.foldl saveRegister s).rip,adjust,[])]) ++
    [((framed s).rip,move .rbx .rsi,[]),((step (move .rbx .rsi) (framed s)).rip,move .rbp .rdx,[]),
      ((step (move .rbp .rdx) (step (move .rbx .rsi) (framed s))).rip,move .r12 .rcx,[]),
      ((step (move .r12 .rcx) (step (move .rbp .rdx) (step (move .rbx .rsi) (framed s)))).rip,
        ⟨.bin .xor .d (.reg .rcx) (.reg .rcx),2⟩,[]),
      ((step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx),2⟩ (step (move .r12 .rcx)
        (step (move .rbp .rdx) (step (move .rbx .rsi) (framed s))))).rip,⟨.mov .d (.reg .rax) (.imm 131072),5⟩,[])] = _
  rw [pushedPC,move_effect _ .rbx .rsi active,move_effect _ .rbp .rdx (by exact active),
      move_effect _ .r12 .rcx (by exact active),step_xor_reg_reg _ _ _ (by exact active)]
  simp only [framed_pc,BitVec.add_assoc,List.append_assoc]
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

theorem Invocation.enter_grants {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) {e : Event}
    (seen : e ∈ observations enterCode s) {a : DataAccess} (member : a ∈ e.2.2) :
    DataPermitted c.authority a := by
  rw [enter_trace s c.live, enterTrace] at seen
  rcases List.mem_append.mp seen with push | other
  · obtain ⟨i, fits, atStack⟩ := push_offset saveSlots _ _ push member
    change i < 6 at fits
    rw [atStack, frame_shifted (s.regs.get .rsp) (8 * (i + 1)) (by omega)]
    exact frame_write c _ 8 (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at other

    rcases other with rfl | rfl | rfl | rfl | rfl | rfl <;> cases member

theorem Invocation.first {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    LinkedReplay (family profile base) c.authority s (enterTrace base (s.regs.get .rsp)) (saved s) := by
  have steps := enter_effect s c.live
  have events := enter_trace s c.live
  rw [c.pc] at events
  rw [←events,←steps]
  exact fragment_replay (enter_checked profile) (by simpa using c.pc) c.parentCode c.wrapper_code
    (fun _ e _ h => c.enter_grants e h) (by rw [steps];exact c.live)
end Crypto.Kzg.ExtendedCells.X86_64
