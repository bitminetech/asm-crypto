import Proofs.BlsFp2Sgn0.X86Code
import Proofs.BlsFp2SignBit.X86StandardEntry
import Proofs.BlsFpCanonical.X86Prepared
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.BlsFp2Sgn0.X86_64

open X86

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (saveSlots saveCode enteredFrame entered_frame_register
  entered_frame_stack entered_frame_live entered_frame_pc run_save_registers allocate_frame frame_saved_memory pushedMemory)
open Crypto.Poly1305.X86_64 (move move_effect load_word_effect execute_append)

open Crypto.BlsFpCanonical.X86_64 (framed framed_effect framed_stack framed_reg framed_pc framed_memory)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (lea_from)

def canonicalBase (base : Val) : Val := base + BitVec.ofInt 64 x86CanonicalDelta
def firstLink (base : Val) : Val := base + 33#64
def secondLink (base : Val) : Val := base + 112#64

def prepareFirst : List Instr :=
  [move .rbx .rsi, move .rbp .rdi, ⟨.lea .q .rdi (fromReg .rbp), 4⟩, ⟨.lea .q .rsi (fromReg .rsp), 4⟩]

def firstArgs (s : Cpu) : Cpu := {
  s with
    regs := (((s.regs.set .rbx (s.regs.get .rsi)).set .rbp (s.regs.get .rdi)).set .rdi (s.regs.get .rdi)).set .rsi (s.regs.get .rsp)
    rip := s.rip + 14#64
}

def entered (s : Cpu) := firstArgs (framed s)

theorem prepare_first_effect (s : Cpu) (live : s.ms = none) :
    execute prepareFirst s = firstArgs s := by
  simp (config := {decide := true}) [prepareFirst, firstArgs, execute, move_effect, lea_from, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

theorem first_entry (s : Cpu) (live : s.ms = none) : execute beforeFirst s = entered s := by
  have split : beforeFirst = Crypto.BlsFpCanonical.X86_64.prologue ++ prepareFirst := rfl
  rw [split, execute_append, framed_effect _ live, prepare_first_effect _ (by exact live)]
  rfl

structure FirstFacts (s : Cpu) : Prop where
  stack : (entered s).regs.get .rsp = s.regs.get .rsp - 104#64
  scratch : (entered s).regs.get .rsi = s.regs.get .rsp - 104#64
  low : (entered s).regs.get .rdi = s.regs.get .rdi
  destination : (entered s).regs.get .rbx = s.regs.get .rsi
  input : (entered s).regs.get .rbp = s.regs.get .rdi
  memory : (entered s).mem = pushedMemory s 6
  pc : (entered s).rip = s.rip + 28#64
  live : (entered s).ms = s.ms

theorem first_facts (s : Cpu) : FirstFacts s := by
  have same (r : GPR) (different : r ≠ .rsp) := framed_reg s r different
  constructor <;> simp (config := {decide := true}) [entered, firstArgs, same, framed_stack,
    framed_pc, framed_memory, Crypto.BlsFpCanonical.X86_64.locals, Crypto.BlsFpCanonical.X86_64.stack,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]
  all_goals rfl

theorem first_edge {base : Val} (s : Cpu) (site : s.rip = base + 28#64) (live : s.ms = none)
    (canonicalTarget : canonical (canonicalBase base) = true) :
    step firstCall s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (firstLink base)
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := canonicalBase base} := by
  have target : s.rip + 5#64 + BitVec.ofInt 64 (x86CanonicalDelta - 33) = canonicalBase base := by
    rw [site, canonicalBase, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have link : s.rip + 5#64 = firstLink base := by rw [site, firstLink, BitVec.add_assoc]; rfl
  rw [firstCall, step_call_rel _ live (by rw [target]; exact canonicalTarget), target, link]
  rfl

theorem second_edge {base : Val} (s : Cpu) (site : s.rip = base + 107#64) (live : s.ms = none)
    (canonicalTarget : canonical (canonicalBase base) = true) :
    step secondCall s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (secondLink base)
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := canonicalBase base} := by
  have target : s.rip + 5#64 + BitVec.ofInt 64 (x86CanonicalDelta - 112) = canonicalBase base := by
    rw [site, canonicalBase, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have link : s.rip + 5#64 = secondLink base := by rw [site, secondLink, BitVec.add_assoc]; rfl
  rw [secondCall, step_call_rel _ live (by rw [target]; exact canonicalTarget), target, link]
  rfl

end Crypto.BlsFp2Sgn0.X86_64
