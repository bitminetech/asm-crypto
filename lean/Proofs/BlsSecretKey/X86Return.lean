import Proofs.BlsSecretKey.X86Loaded
import Proofs.ChaCha20.X86Finish
import Proofs.ModularAdd.X86ModulusEffect

namespace Crypto.BlsSecretKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg returnInstr return_effect)
open Crypto.Poly1305.X86_64 (execute_append saveWord step_mov immediate immediate_effect)
open Crypto.P256.ModAdd.X86_64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.X86_64 (byteView byteView_write64)

def writeKey : List Instr :=
  [saveWord .rsi 0 .rax 3, saveWord .rsi 8 .rcx 4, saveWord .rsi 16 .rdx 4, saveWord .rsi 24 .r8 4]

def storedKey (s : Cpu) : Cpu :=
  let out := s.regs.get .rsi
  let m0 := s.mem.writeSize .q out (s.regs.get .rax)
  let m1 := m0.writeSize .q (out + 8#64) (s.regs.get .rcx)
  let m2 := m1.writeSize .q (out + 16#64) (s.regs.get .rdx)
  {s with mem := m2.writeSize .q (out + 24#64) (s.regs.get .r8), rip := s.rip + 15#64}

set_option maxRecDepth 12000 in
theorem store_effect (s : Cpu) (live : s.ms = none) : execute writeKey s = storedKey s := by
  have full (v : Val) : v &&& Size.q.mask = v := BitVec.and_allOnes
  simp (config := {decide := true}) [writeKey, execute, step_mov, saveWord, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setRip,
    Cpu.writeMem, fromReg, Ea.addr, Ea.offset, Value.trunc, BitVec.add_assoc, storedKey, full]

theorem stored_memory (s : Cpu) :
    byteView (storedKey s).mem = writeLimbs (byteView s.mem) (s.regs.get .rsi) (keyRegisters s) := by
  simp [storedKey, writeLimbs, writeWords, wordAt, keyRegisters, byteView_write64]

def finish (s : Cpu) (status : Val) : Cpu :=
  {s with
    regs := (s.regs.set .rax status).set .rsp (s.regs.get .rsp + 8#64)
    rip := s.mem.readSize .q (s.regs.get .rsp) }

theorem finish_effect (s : Cpu) (status : Val) (live : s.ms = none)
    (fits : Value.trunc .d status = status)
    (canonicalLink : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    execute [immediate .rax status, returnInstr] s = finish s status := by
  simp only [execute, List.foldl_cons, List.foldl_nil, immediate_effect _ _ _ fits live]
  rw [return_effect]
  · simp [finish, Regs.get_set_ne]
  · simp [Cpu.stopped, live]
  · simpa [Regs.get_set_ne] using canonicalLink

theorem return_valid (s : Cpu) (live : s.ms = none)
    (canonicalLink : canonical ((storedKey s).mem.readSize .q (s.regs.get .rsp)) = true) :
    execute success s = finish (storedKey s) 0#64 := by
  rw [show success = writeKey ++ [immediate .rax 0, returnInstr] by rfl,
    execute_append, store_effect _ live]
  exact finish_effect _ _ live (by decide +kernel) canonicalLink

theorem return_invalid (s : Cpu) (live : s.ms = none)
    (canonicalLink : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    execute X86_64.failure s = finish s 4#64 :=
  finish_effect _ _ live (by decide +kernel) canonicalLink

end Crypto.BlsSecretKey.X86_64
