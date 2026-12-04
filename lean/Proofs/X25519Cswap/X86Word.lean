import Proofs.X25519Cswap.X86Code
import Proofs.X25519Cswap.Mask
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Proofs.X86_64.PlatformFrame
import Proofs.Poly1305.X86MacFragments

namespace Crypto.X25519Cswap.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (load_word_effect move move_effect)
open Crypto.X86_64 (savedReg platformState)

def wordAddress (s : Cpu) (r : GPR) (offset : Nat) : Val :=
  s.regs.get r + BitVec.ofNat 64 offset

def swapMemory (s : Cpu) (offset : Nat) (swap : Bool) : Mem :=
  let a := wordAddress s .rdi offset
  let b := wordAddress s .rsi offset
  let x := s.mem.readSize .q a
  let y := s.mem.readSize .q b
  (s.mem.writeSize .q a (if swap then y else x)).writeSize .q b (if swap then x else y)

structure WordResult (s : Cpu) (offset : Nat) (swap : Bool) (out : Cpu) : Prop where
  memory : out.mem = swapMemory s offset swap
  left : out.regs.get .rdi = s.regs.get .rdi
  right : out.regs.get .rsi = s.regs.get .rsi
  mask : out.regs.get .rdx = s.regs.get .rdx
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : platformState out = platformState s

private theorem store_word (s : Cpu) (dst src : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.mem (fromReg dst off)) (.reg src), len⟩ s =
      { s with
        mem := s.mem.writeSize .q (s.regs.get dst + off) (s.regs.get src)
        rip := s.rip + BitVec.ofNat 64 len } := by
  rw [step_mov_mem_reg .q _ _ live rfl]
  simp [Cpu.getReg, fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem swapWord_effect (s : Cpu) (offset : Nat) (swap : Bool)
    (live : s.ms = none) (mask : s.regs.get .rdx = maskWord swap) :
    WordResult s offset swap (execute (swapWord offset) s) := by
  have moved : ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩ = move .r8 .rax := rfl
  constructor
  all_goals
    simp only [swapWord, execute, List.foldl_cons, List.foldl_nil, moved]
    simp (config := {decide := true}) [load_word_effect, move_effect, store_word, step_and_reg_reg,
      step_xor_reg_reg, Cpu.undefBit, Cpu.getReg, Value.writeView_q, Value.trunc_q, Live, live,
      Regs.get_set_ne, Regs.get_set_same, swapMemory, wordAddress, mask, masked_left, masked_right,
      platformState, Flags.logic, Flags.fromResult]
  intro i
  fin_cases i <;> simp (config := {decide := true}) [savedReg, Regs.get_set_ne, Regs.get_set_same]

end Crypto.X25519Cswap.X86_64
