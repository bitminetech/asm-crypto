import Proofs.BlsFpToBytes.X86StandardEntry
import Proofs.BlsFpToBytes.Reversal
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.BlsFpToBytes.X86_64.StandardCall

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect saveWord save_word_effect)

theorem bswap_eq_reverse (w : Val) : Value.bswap .q w = Arm64.rev64 w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Value.bswap, Value.byteRev, Value.trunc_q, Size.bytes, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Arm64.rev64]
  interval_cases i <;> simp (config := {decide := true})
  all_goals
    simp only [← BitVec.getLsbD_eq_getElem]
    repeat' first | rw [BitVec.getLsbD_append] | rw [BitVec.getLsbD_extractLsb']
    simp (config := {decide := true})

theorem bswap_step (s : Cpu) (live : s.ms = none) :
    step ⟨.bswap .q .rax, 3⟩ s =
      {s with regs := s.regs.set .rax (Arm64.rev64 (s.regs.get .rax)), rip := s.rip + 3#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg, bswap_eq_reverse]

def sourceAddress (s : Cpu) (index : Nat) : Val := s.regs.get .rsp + BitVec.ofNat 64 (8 * index)
def outputAddress (s : Cpu) (index : Nat) : Val := s.regs.get .rbx + BitVec.ofNat 64 (8 * (5 - index))

def encodedLimb (s : Cpu) (index : Nat) : Cpu :=
  let word := Arm64.rev64 (s.mem.readSize .q (sourceAddress s index))
  let loadLength : Nat := if index = 0 then 4 else 5
  let storeLength : Nat := if index = 5 then 3 else 4
  {s with
    regs := s.regs.set .rax word
    mem := s.mem.writeSize .q (outputAddress s index) word
    rip := s.rip + BitVec.ofNat 64 (loadLength + 3 + storeLength)}

set_option maxRecDepth 8000 in
theorem encode_limb_effect (s : Cpu) (index : Nat) (live : s.ms = none) :
    execute (encodeLimb index) s = encodedLimb s index := by
  simp (config := {decide := true}) [execute, encodeLimb, load_word_effect, bswap_step, save_word_effect,
    encodedLimb, sourceAddress, outputAddress, live, Regs.get_set_same, Regs.get_set_ne, BitVec.ofNat_add, BitVec.add_assoc]

theorem encode_limb_memory (s : Cpu) (index : Nat) (live : s.ms = none) :
    (execute (encodeLimb index) s).mem = s.mem.writeSize .q (outputAddress s index)
      (Arm64.rev64 (s.mem.readSize .q (sourceAddress s index))) :=
  congrArg Cpu.mem (encode_limb_effect s index live)

theorem encode_limb_rsp (s : Cpu) (index : Nat) (live : s.ms = none) :
    (execute (encodeLimb index) s).regs.get .rsp = s.regs.get .rsp := by
  rw [encode_limb_effect _ _ live]; simp [encodedLimb, Regs.get_set_ne]

theorem encode_limb_rbx (s : Cpu) (index : Nat) (live : s.ms = none) :
    (execute (encodeLimb index) s).regs.get .rbx = s.regs.get .rbx := by
  rw [encode_limb_effect _ _ live]; simp [encodedLimb, Regs.get_set_ne]

end Crypto.BlsFpToBytes.X86_64.StandardCall
