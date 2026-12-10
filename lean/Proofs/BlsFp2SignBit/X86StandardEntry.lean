import Proofs.BlsFp2SignBit.X86StandardCode
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (saveSlots saveCode enteredFrame entered_frame_register
  entered_frame_stack entered_frame_live entered_frame_pc run_save_registers allocate_frame frame_saved_memory pushedMemory)
open Crypto.Poly1305.X86_64 (move move_effect load_word_effect execute_append)

def signBase (base : Val) : Val := base + BitVec.ofInt 64 x86SignDelta
def firstLink (base : Val) : Val := base + 33#64
def secondLink (base : Val) : Val := base + 50#64

def prepareFirst : List Instr :=
  [move .rbx .rsi, move .rbp .rdi, ⟨.lea .q .rdi (fromReg .rbp), 4⟩, ⟨.lea .q .rsi (fromReg .rsp), 4⟩]

def firstArgs (s : Cpu) : Cpu := {
  s with
    regs := (((s.regs.set .rbx (s.regs.get .rsi)).set .rbp (s.regs.get .rdi)).set .rdi (s.regs.get .rdi)).set .rsi (s.regs.get .rsp)
    rip := s.rip + 14#64
}

def entered (s : Cpu) := firstArgs (enteredFrame .key s)

theorem lea_from (s : Cpu) (dst src : GPR) (offset : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.lea .q dst (fromReg src offset), len⟩ s =
      {s with regs := s.regs.set dst (s.regs.get src + offset), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, live, Cpu.stopped, fromReg, Ea.addr, Ea.offset, Cpu.setReg, Cpu.setRip,
    Value.writeView_q, BitVec.add_comm]

theorem prologue_effect (s : Cpu) (live : s.ms = none) : execute (saveCode .key) s = enteredFrame .key s := by
  have saved := run_save_registers saveSlots s live
  change execute (saveSlots.map (fun (reg, length) => ⟨.push .q (.reg reg), length⟩)) s = _ at saved
  rw [saveCode, execute_append, saved]
  let state := saveSlots.foldl Crypto.HMACSHA256.X86_64.saveRegister s
  change step (Crypto.HMACSHA256.X86_64.allocate .key) state = _
  have running : state.ms = none := live
  exact allocate_frame .key state running

theorem prepare_first_effect (s : Cpu) (live : s.ms = none) :
    execute prepareFirst s = firstArgs s := by
  simp (config := {decide := true}) [prepareFirst, firstArgs, execute, move_effect, lea_from, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

theorem first_entry (s : Cpu) (live : s.ms = none) : execute beforeFirst s = entered s := by
  have split : beforeFirst = saveCode .key ++ prepareFirst := by
    simp only [beforeFirst, saveCode, prepareFirst, List.append_assoc]
    rfl
  rw [split, execute_append, prologue_effect _ live,
    prepare_first_effect _ ((entered_frame_live .key s).trans live)]
  rfl

structure FirstFacts (s : Cpu) : Prop where
  stack : (entered s).regs.get .rsp = s.regs.get .rsp - 56#64
  scratch : (entered s).regs.get .rsi = s.regs.get .rsp - 56#64
  low : (entered s).regs.get .rdi = s.regs.get .rdi
  destination : (entered s).regs.get .rbx = s.regs.get .rsi
  input : (entered s).regs.get .rbp = s.regs.get .rdi
  memory : (entered s).mem = pushedMemory s 6
  pc : (entered s).rip = s.rip + 28#64
  live : (entered s).ms = s.ms

theorem first_facts (s : Cpu) : FirstFacts s := by
  have frame := entered_frame_stack .key s
  have same := entered_frame_register .key s
  have pc := entered_frame_pc .key s
  have mem := frame_saved_memory .key s
  have live := entered_frame_live .key s
  constructor <;> simp (config := {decide := true}) [entered, firstArgs, same, frame, pc, mem, live,
    Crypto.HMACSHA256.X86_64.HmacRoutine.allocLength, Crypto.HMACSHA256.X86_64.HmacRoutine.locals,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, BitVec.sub_sub]
  all_goals rfl

def secondArgs (s : Cpu) : Cpu := {
  s with
    regs := ((s.regs.set .r12 (s.mem.readSize .q (s.regs.get .rsp))).set .rdi (s.regs.get .rbp + 48#64)).set .rsi (s.regs.get .rsp)
    rip := s.rip + 12#64
}

theorem second_entry (s : Cpu) (live : s.ms = none) : execute beforeSecond s = secondArgs s := by
  simp (config := {decide := true}) [beforeSecond, secondArgs, execute, load_word_effect, lea_from, live, Regs.get_set_ne,
    BitVec.add_assoc]

theorem first_edge {base : Val} (s : Cpu) (site : s.rip = base + 28#64) (live : s.ms = none)
    (canonicalSign : canonical (signBase base) = true) :
    step firstCall s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (firstLink base)
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := signBase base} := by
  have target : s.rip + 5#64 + BitVec.ofInt 64 (x86SignDelta - 33) = signBase base := by
    rw [site, signBase, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have link : s.rip + 5#64 = firstLink base := by rw [site, firstLink, BitVec.add_assoc]; rfl
  rw [firstCall, step_call_rel _ live (by rw [target]; exact canonicalSign), target, link]
  rfl

theorem second_edge {base : Val} (s : Cpu) (site : s.rip = base + 45#64) (live : s.ms = none)
    (canonicalSign : canonical (signBase base) = true) :
    step secondCall s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (secondLink base)
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := signBase base} := by
  have target : s.rip + 5#64 + BitVec.ofInt 64 (x86SignDelta - 50) = signBase base := by
    rw [site, signBase, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have link : s.rip + 5#64 = secondLink base := by rw [site, secondLink, BitVec.add_assoc]; rfl
  rw [secondCall, step_call_rel _ live (by rw [target]; exact canonicalSign), target, link]
  rfl

end Crypto.BlsFp2SignBit.X86_64.StandardCall
