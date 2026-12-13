import Proofs.KzgShiftVals.X86Invocation

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Crypto.Kzg.ShiftVals.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers)

def reserveInstruction : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩

def reservedState (s : Cpu) : Cpu :=
  let start := saveSlots.foldl saveRegister s
  { start with
    regs := start.regs.set .rsp (start.regs.get .rsp - 72#64)
    flags := Flags.sub .q (start.regs.get .rsp) 72#64 start.flags
    rip := start.rip + 4#64 }

def cursors (s : Cpu) : Cpu :=
  { s with
    regs := ((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.mem.readSize .q (s.regs.get .rsi))).set .r12 (s.regs.get .rdx)
    rip := s.rip + 9#64 }

def entered (s : Cpu) : Cpu := cursors (reservedState s)

private theorem entry_moves (s : Cpu) (live : s.ms = none) :
    execute [move .rbx .rdi, loadCount, move .r12 .rdx] s = cursors s := by
  let a := step (move .rbx .rdi) s
  let b := step loadCount a
  have first := move_effect s .rbx .rdi live
  have liveA : a.ms = none := by rw [show a = _ from first]; exact live
  have second : b = {a with
      regs := a.regs.set .rbp (a.mem.readSize .q (a.regs.get .rsi)), rip := a.rip + 3#64} := by
    change step loadCount a = _
    rw [loadCount, step_mov_reg_mem .q .rbp _ liveA rfl]
    simp [Cpu.getReg, Cpu.setReg, Cpu.setRip, Ea.offset, Value.trunc_q, Value.writeView_q]
  have liveB : b.ms = none := by rw [second]; exact liveA
  have third := move_effect b .r12 .rdx liveB
  change step (move .r12 .rdx) b = cursors s
  rw [third, second, show a = _ from first]
  simp [cursors, Regs.get_set_ne, BitVec.add_assoc]

theorem enter_effect (s : Cpu) (live : s.ms = none) : execute enter s = entered s := by
  have pushed := run_save_registers saveSlots s live
  change execute _ s = _ at pushed
  have shape : enter = (saveSlots.map (fun (r, len) => ⟨.push .q (.reg r), len⟩)) ++
      ([reserveInstruction] ++ [move .rbx .rdi, loadCount, move .r12 .rdx]) := rfl
  rw [shape, execute_append, pushed, execute_append]
  let t := saveSlots.foldl saveRegister s
  have active : t.ms = none := live
  have frame : execute [reserveInstruction] t = reservedState s := by
    change step reserveInstruction t = _
    rw [reserveInstruction, step_sub_reg_imm _ _ _ active, Value.writeView_q, Value.trunc_q]
    simp [Cpu.getReg, Flags.subResult, reservedState, t, Value.trunc_q]
  rw [frame]
  exact entry_moves (reservedState s) live

structure Entered (s out : Cpu) : Prop where
  rip : out.rip = s.rip + 23#64
  stack : out.regs.get .rsp = (powerArea s).base
  values : out.regs.get .rbx = s.regs.get .rdi
  count : out.regs.get .rbp = (saveSlots.foldl saveRegister s).mem.readSize .q (s.regs.get .rsi)
  factor : out.regs.get .r12 = s.regs.get .rdx
  memory : out.mem = (saveSlots.foldl saveRegister s).mem
  live : out.ms = s.ms

private theorem save_keep (slots : List (GPR × Nat)) (s : Cpu) (r : GPR) (outside : .rsp ≠ r) :
    (slots.foldl saveRegister s).regs.get r = s.regs.get r := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    rw [List.foldl_cons, ih]
    exact Regs.get_set_ne _ _ _ _ outside

private theorem saved_stack (s : Cpu) : (saveSlots.foldl saveRegister s).regs.get .rsp = s.regs.get .rsp - 48#64 := by
  simp only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, Regs.get_set_same, BitVec.sub_sub]
  rfl

private theorem saved_rip (s : Cpu) : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
  simp only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
  rfl

theorem reserve_fields (s : Cpu) (live : s.ms = none) :
    execute (saveSlots.map (fun (r, len) => ⟨.push .q (.reg r), len⟩) ++ [reserveInstruction]) s =
      reservedState s := by
  have saves := run_save_registers saveSlots s live
  change execute _ s = _ at saves
  rw [execute_append, saves]
  let t := saveSlots.foldl saveRegister s
  have active : t.ms = none := live
  change step reserveInstruction t = _
  rw [reserveInstruction, step_sub_reg_imm _ _ _ active, Value.writeView_q, Value.trunc_q]
  simp [Cpu.getReg, Flags.subResult, reservedState, t, Value.trunc_q]

theorem reserved_pc (s : Cpu) : (reservedState s).rip = s.rip + 14#64 := by
  change (saveSlots.foldl saveRegister s).rip + 4#64 = _
  rw [saved_rip, BitVec.add_assoc]
  rfl

theorem reserved_arg (s : Cpu) (r : GPR) (different : .rsp ≠ r) :
    (reservedState s).regs.get r = s.regs.get r := by
  change ((saveSlots.foldl saveRegister s).regs.set .rsp _).get r = _
  rw [Regs.get_set_ne _ _ _ _ different]
  exact save_keep _ _ _ different

private theorem save_live (slots : List (GPR × Nat)) (s : Cpu) :
    (slots.foldl saveRegister s).ms = s.ms := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih => exact ih (saveRegister s slot)

theorem reserved_live (s : Cpu) : (reservedState s).ms = s.ms :=
  save_live saveSlots s

theorem enter_fields (s : Cpu) : Entered s (entered s) := by
  let t := reservedState s
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, save_live saveSlots s⟩
  · change (saveSlots.foldl saveRegister s).rip + 4#64 + 9#64 = _
    rw [saved_rip, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · have stack : t.regs.get .rsp = (powerArea s).base := by
      change ((saveSlots.foldl saveRegister s).regs.set .rsp _).get .rsp = _
      rw [Regs.get_set_same, saved_stack, BitVec.sub_sub]
      rfl
    change (((t.regs.set .rbx _).set .rbp _).set .r12 _).get .rsp = _
    simp only [Regs.get_set_ne _ _ _ _ (by decide : .r12 ≠ .rsp),
      Regs.get_set_ne _ _ _ _ (by decide : .rbp ≠ .rsp),
      Regs.get_set_ne _ _ _ _ (by decide : .rbx ≠ .rsp)]
    exact stack
  · change (((t.regs.set .rbx _).set .rbp _).set .r12 _).get .rbx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : .r12 ≠ .rbx), Regs.get_set_ne _ _ _ _ (by decide : .rbp ≠ .rbx),
      Regs.get_set_same]
    exact reserved_arg s .rdi (by decide)
  · change (((t.regs.set .rbx _).set .rbp _).set .r12 _).get .rbp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : .r12 ≠ .rbp), Regs.get_set_same]
    change t.mem.readSize .q (t.regs.get .rsi) = _
    rw [reserved_arg s .rsi (by decide)]
    rfl
  · change (((t.regs.set .rbx _).set .rbp _).set .r12 _).get .r12 = _
    rw [Regs.get_set_same]
    exact reserved_arg s .rdx (by decide)

end Crypto.Kzg.ShiftVals.X86_64
