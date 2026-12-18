import Proofs.BlsFp2Sgn0.X86ADXCode
import Proofs.BlsFp2SignBit.X86StandardEntry
import Proofs.BlsFp2Sgn0.X86Entry
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.BlsFp2Sgn0.X86_64.ADX

open X86

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (saveSlots saveCode enteredFrame entered_frame_register
  entered_frame_stack entered_frame_live entered_frame_pc run_save_registers allocate_frame frame_saved_memory pushedMemory)
open Crypto.Poly1305.X86_64 (move move_effect load_word_effect execute_append)

open Crypto.BlsFpCanonical.X86_64 (framed framed_effect framed_stack framed_reg framed_pc framed_memory)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (lea_from)

def canonicalBase (base : Val) : Val := base + BitVec.ofInt 64 x86ADXCanonicalDelta
theorem first_edge {base : Val} (s : Cpu) (site : s.rip = base + 28#64) (live : s.ms = none)
    (canonicalTarget : canonical (canonicalBase base) = true) :
    step firstCall s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (firstLink base)
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := canonicalBase base} := by
  have target : s.rip + 5#64 + BitVec.ofInt 64 (x86ADXCanonicalDelta - 33) = canonicalBase base := by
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
  have target : s.rip + 5#64 + BitVec.ofInt 64 (x86ADXCanonicalDelta - 112) = canonicalBase base := by
    rw [site, canonicalBase, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have link : s.rip + 5#64 = secondLink base := by rw [site, secondLink, BitVec.add_assoc]; rfl
  rw [secondCall, step_call_rel _ live (by rw [target]; exact canonicalTarget), target, link]
  rfl

end Crypto.BlsFp2Sgn0.X86_64.ADX
