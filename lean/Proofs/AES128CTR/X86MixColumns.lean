import Proofs.AES128CTR.X86MixMemory

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.X86_64 (read64_write64)

private def xorSpWord (src : GPR) (offset : Nat) : Instr :=
  ⟨.bin .xor .q (.mem (fromReg .rsp (BitVec.ofNat 64 offset))) (.reg src), if offset = 0 then 4 else 5⟩

private theorem xor_sp_word_len (src : GPR) (offset : Nat) :
    (xorSpWord src offset).len = if offset = 0 then 4 else 5 := rfl

private def xorSpWordResult (s : Cpu) (src : GPR) (offset : Nat) : Cpu :=
  let dest := s.regs.get .rsp + BitVec.ofNat 64 offset
  let result := s.mem.readSize .q dest ^^^ s.regs.get src
  { s.undefBit.2 with
    mem := s.mem.writeSize .q dest result
    flags := Flags.logic .q result s.undefBit.1 s.flags
    rip := s.rip + BitVec.ofNat 64 (if offset = 0 then 4 else 5)}

private theorem xor_sp_word_effect (s : Cpu) (src : GPR) (offset : Nat) (live : s.ms = none) :
    step (xorSpWord src offset) s = xorSpWordResult s src offset := by
  simp [xorSpWord, xorSpWordResult, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Cpu.writeMem, fromReg, Ea.addr, Ea.offset,
    Cpu.setFlags, Cpu.setRip, Value.trunc_q, Cpu.undefBit, BitVec.add_comm]

def mixTopLoad : Instr := loadWord .r9 .rdi 56#64 4

def xtimeLaneCode (i : Fin 8) : List Instr :=
  if i.val = 0 then [xorSpWord .r9 0]
  else
    [loadWord .rax .rdi (BitVec.ofNat 64 (8 * (i.val - 1))) (if i.val = 1 then 3 else 4),
      xorSpWord .rax (8 * i.val)] ++
      if i.val = 1 ∨ i.val = 3 ∨ i.val = 4 then [xorSpWord .r9 (8 * i.val)] else []

set_option maxRecDepth 8192 in
theorem mix_xtime_bound :
    (((mixInstructions.drop 1).drop 54).take 19).mapM decodeChunk =
      some (mixTopLoad :: (List.finRange 8).flatMap xtimeLaneCode) := by
  decide +kernel

def readMixPlanes (s : Cpu) (base : GPR) : Planes 64 :=
  fun i => s.mem.readSize .q (laneAddress (s.regs.get base) i)

private def xtimeInput (s : Cpu) (i : Fin 8) : Val :=
  if i.val = 0 then s.regs.get .r9
  else
    let low := readMixPlanes s .rdi (Fin.ofNat 8 (i.val - 1))
    if i.val = 1 ∨ i.val = 3 ∨ i.val = 4 then low ^^^ s.regs.get .r9 else low

theorem mix_xtime_input (s : Cpu) (top : s.regs.get .r9 = readMixPlanes s .rdi 7) (i : Fin 8) :
    xtimeInput s i = timesX (readMixPlanes s .rdi) i := by
  fin_cases i <;> simp [xtimeInput, timesX, Vector.get, top]
  rfl

def xtimeLaneUpdate (s : Cpu) (i : Fin 8) : Mem :=
  let address := laneAddress (s.regs.get .rsp) i
  let old := readMixPlanes s .rsp i
  if i.val = 0 then s.mem.writeSize .q address (old ^^^ s.regs.get .r9)
  else
    let moved := old ^^^ readMixPlanes s .rdi (Fin.ofNat 8 (i.val - 1))
    let front := s.mem.writeSize .q address moved
    if i.val = 1 ∨ i.val = 3 ∨ i.val = 4 then front.writeSize .q address (moved ^^^ s.regs.get .r9)
    else front

theorem xtime_lane_value (s : Cpu) (i : Fin 8) (top : s.regs.get .r9 = readMixPlanes s .rdi 7) :
    (xtimeLaneUpdate s i).readSize .q (laneAddress (s.regs.get .rsp) i) =
      readMixPlanes s .rsp i ^^^ timesX (readMixPlanes s .rdi) i := by
  rw [← mix_xtime_input s top]
  fin_cases i <;> simp [xtimeLaneUpdate, xtimeInput, read64_write64, BitVec.xor_assoc]

def runXtimeLane (s : Cpu) (i : Fin 8) : Cpu := execute (xtimeLaneCode i) s

set_option maxRecDepth 8192 in
theorem xtime_lane_effect (s : Cpu) (i : Fin 8) (live : s.ms = none) :
    let out := runXtimeLane s i
    out.mem = xtimeLaneUpdate s i ∧ out.ms = none ∧
    (∀ r, r ≠ .rax → out.regs.get r = s.regs.get r) ∧
    out.rip = s.rip + BitVec.ofNat 64 (((xtimeLaneCode i).map Instr.len).sum) := by
  have load (off : Val) (len : Nat) := load_word_effect s .rax .rdi off len live
  have update (u : Cpu) (r : GPR) (n : Nat) (active : u.ms = none) := xor_sp_word_effect u r n active
  have keep (r : GPR) (v : Val) (other : r ≠ .rax) :
      (s.regs.set .rax v).get r = s.regs.get r := Regs.get_set_ne _ _ _ _ other.symm
  fin_cases i <;>
    simp (config := {decide := true}) [runXtimeLane, xtimeLaneCode, execute, load, update, xorSpWordResult,
      xor_sp_word_len, xtimeLaneUpdate, readMixPlanes, laneAddress, Cpu.undefBit,
      Regs.get_set_same, read64_write64, BitVec.add_assoc, live]
  all_goals
    intro r other
    exact keep r _ other

end Crypto.AES128CTR.X86_64
