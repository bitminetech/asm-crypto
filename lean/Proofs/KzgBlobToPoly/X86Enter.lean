import Proofs.KzgBlobToPoly.X86Invocation

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers)

def reserveInstruction : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩

def reservedState (s : Cpu) : Cpu :=
  let start := saveSlots.foldl saveRegister s
  { start with
    regs := start.regs.set .rsp (start.regs.get .rsp - 8#64)
    flags := Flags.sub .q (start.regs.get .rsp) 8#64 start.flags
    rip := start.rip + 4#64 }

def cursors (s : Cpu) : Cpu :=
  { s with
    regs := ((s.regs.set .rbx (s.regs.get .rdx)).set .rbp (s.regs.get .rdi)).set .r12 (countWord s)
    rip := s.rip + 9#64 }

def indexZero : Instr := ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩

def guarded (s : Cpu) : Cpu := step indexZero s

def entered (s : Cpu) : Cpu := guarded (cursors (reservedState s))

theorem entry_moves (s : Cpu) (live : s.ms = none) :
    execute [move .rbx .rdx, move .rbp .rdi, countLoad] s = cursors s := by
  let a := step (move .rbx .rdx) s
  let b := step (move .rbp .rdi) a
  have first := move_effect s .rbx .rdx live
  have liveA : a.ms = none := by rw [show a = _ from first]; exact live
  have second := move_effect a .rbp .rdi liveA
  have liveB : b.ms = none := by rw [show b = _ from second]; exact liveA
  change step countLoad b = cursors s
  rw [countLoad, step_mov_reg_mem _ _ _ liveB rfl, show b = _ from second, show a = _ from first]
  simp (config := {decide := true}) [cursors, countWord, countArea, Ea.addr, Ea.offset, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q, BitVec.add_assoc]

theorem enter_effect (s : Cpu) (live : s.ms = none) : execute enter s = entered s := by
  have pushed := run_save_registers saveSlots s live
  change execute _ s = _ at pushed
  have shape : enter = (saveSlots.map (fun (r, len) => ⟨.push .q (.reg r), len⟩)) ++
      ([reserveInstruction] ++ ([move .rbx .rdx, move .rbp .rdi, countLoad] ++ [indexZero])) := rfl
  rw [shape, execute_append, pushed, execute_append]
  let t := saveSlots.foldl saveRegister s
  have active : t.ms = none := live
  have frame : execute [reserveInstruction] t = reservedState s := by
    change step reserveInstruction t = _
    rw [reserveInstruction, step_sub_reg_imm _ _ _ active, Value.writeView_q, Value.trunc_q]
    simp [Cpu.getReg, Flags.subResult, reservedState, t, Value.trunc_q]
  rw [frame]
  rw [execute_append, entry_moves (reservedState s) live]
  rfl

structure Entered (s out : Cpu) : Prop where
  rip : out.rip = s.rip + 26#64
  stack : out.regs.get .rsp = s.regs.get .rsp - 56#64
  output : out.regs.get .rbx = s.regs.get .rdx
  input : out.regs.get .rbp = s.regs.get .rdi
  count : out.regs.get .r12 = countWord (reservedState s)
  index : out.regs.get .r13 = 0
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

private theorem zero_effect (s : Cpu) (live : s.ms = none) :
    guarded s = {s with
      regs := s.regs.set .r13 0#64
      rip := s.rip + 3#64
      flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1} } := by
  rw [guarded, indexZero, step_xor_reg_reg _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]

theorem enter_fields (s : Cpu) (live : s.ms = none) : Entered s (entered s) := by
  let t := reservedState s
  have before := save_live saveSlots s
  rw [entered, zero_effect (cursors (reservedState s)) (before.trans live)]
  refine ⟨?_, ?_, ?_, ?_, ?_, by change ((cursors t).regs.set .r13 0#64).get .r13 = 0#64; exact Regs.get_set_same _ _ _, rfl, before⟩
  · change (saveSlots.foldl saveRegister s).rip + 4#64 + 9#64 + 3#64 = _
    rw [saved_rip]
    simp only [BitVec.add_assoc]
    rfl
  · have stack : t.regs.get .rsp = s.regs.get .rsp - 56#64 := by
      change ((saveSlots.foldl saveRegister s).regs.set .rsp _).get .rsp = _
      rw [Regs.get_set_same, saved_stack, BitVec.sub_sub]
      rfl
    change ((((t.regs.set .rbx _).set .rbp _).set .r12 _).set .r13 _).get .rsp = _
    simp only [Regs.get_set_ne _ _ _ _ (by decide : .r13 ≠ .rsp),
      Regs.get_set_ne _ _ _ _ (by decide : .r12 ≠ .rsp),
      Regs.get_set_ne _ _ _ _ (by decide : .rbp ≠ .rsp),
      Regs.get_set_ne _ _ _ _ (by decide : .rbx ≠ .rsp)]
    exact stack
  · change ((((t.regs.set .rbx _).set .rbp _).set .r12 _).set .r13 _).get .rbx = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : .r13 ≠ .rbx), Regs.get_set_ne _ _ _ _ (by decide : .r12 ≠ .rbx),
      Regs.get_set_ne _ _ _ _ (by decide : .rbp ≠ .rbx), Regs.get_set_same]
    exact reserved_arg s .rdx (by decide)
  · change ((((t.regs.set .rbx _).set .rbp _).set .r12 _).set .r13 _).get .rbp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : .r13 ≠ .rbp), Regs.get_set_ne _ _ _ _ (by decide : .r12 ≠ .rbp),
      Regs.get_set_same]
    exact reserved_arg s .rdi (by decide)
  · change ((((t.regs.set .rbx _).set .rbp _).set .r12 _).set .r13 _).get .r12 = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : .r13 ≠ .r12), Regs.get_set_same]

end Crypto.Kzg.BlobToPoly.X86_64
