import Proofs.Secp256k1ECDH.Code
import Proofs.Secp256k1PublicKey.Arithmetic
import Proofs.Secp256k1ECDH.X86Compare
import Proofs.BlsSecretKey.X86Input

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.BlsSecretKey.X86_64 (or_word_effect)

set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

def combine : List Instr :=
  [⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩,
   ⟨.bin .or .q (.reg .rcx) (.reg .r9), 3⟩,
   ⟨.bin .or .q (.reg .rcx) (.reg .r10), 3⟩,
   ⟨.bin .or .q (.reg .rcx) (.reg .r11), 3⟩]

def nonzero : Instr := ⟨.setcc .ne (.reg .rcx), 3⟩
def locateOrder : Instr := ⟨.lea .q .rdx {ripRel := true, disp := 0x222f#64}, 7⟩

def prepareGate : List Instr := combine ++ [nonzero, locateOrder]

theorem low_write (old : Val) (flag : Bool) :
    Value.trunc .b (Value.writeView .b old (if flag then 1 else 0)) = if flag then 1 else 0 := by
  cases flag <;> simp [Value.writeView, Value.trunc, Size.mask, Size.bits] <;> bv_kernel

private def seed (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rcx (s.regs.get .r8), rip := s.rip + 3#64}

private theorem seed_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩ s = seed s := by
  simp [seed, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView]

structure Combined (s t : Cpu) : Prop where
  zero : t.flags.zf = (limbOr (limbs s) == 0#64)
  memory : t.mem = s.mem
  regs : ∀ r, r ≠ .rcx → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + 12#64
  live : t.ms = none

private def orState (s : Cpu) (src : GPR) : Cpu :=
  let value := s.regs.get .rcx ||| s.regs.get src
  {s with
    regs := s.regs.set .rcx value
    flags := Flags.logic .q value (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := s.rip + 3#64}

set_option linter.unusedSimpArgs false in
theorem combine_effect (s : Cpu) (live : s.ms = none) : Combined s (execute combine s) := by
  let a := seed s
  let b := orState a .r9
  let c := orState b .r10
  have shape : execute combine s = orState c .r11 := by
    simp only [combine, execute, List.foldl_cons, List.foldl_nil, seed_effect _ live]
    have second : step ⟨.bin .or .q (.reg .rcx) (.reg .r9), 3⟩ a = b :=
      or_word_effect a .rcx .r9 3 (show a.ms = none from live)
    have third : step ⟨.bin .or .q (.reg .rcx) (.reg .r10), 3⟩ b = c :=
      or_word_effect b .rcx .r10 3 (show b.ms = none from live)
    have fourth : step ⟨.bin .or .q (.reg .rcx) (.reg .r11), 3⟩ c = orState c .r11 :=
      or_word_effect c .rcx .r11 3 (show c.ms = none from live)
    change step _ (step _ (step _ a)) = _
    rw [second, third, fourth]
  rw [shape]
  refine ⟨?_, rfl, ?_, ?_, live⟩
  · simp (config := {decide := true}) [a, b, c, orState, seed, limbOr, limbs, Regs.get_set_ne,
      Regs.get_set_same, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q]
  · intro r away
    simp [a, b, c, orState, seed, Regs.get_set_ne, away.symm]
  · simp only [a, b, c, orState, seed, BitVec.add_assoc]
    rfl

private def checkedLow (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rcx (Value.writeView .b (s.regs.get .rcx) (if Cc.ne.eval s.flags then 1 else 0))
    rip := s.rip + 3#64}

private theorem low_effect (s : Cpu) (live : s.ms = none) :
    step nonzero s = checkedLow s := by
  rw [nonzero, step_setcc_reg .ne .rcx live]
  rfl

private def atOrder (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rdx (s.rip + 0x2236#64), rip := s.rip + 7#64}

private theorem order_effect (s : Cpu) (live : s.ms = none) :
    step locateOrder s = atOrder s := by
  simp [locateOrder, atOrder, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
    Ea.addr, Ea.offset, Value.writeView, BitVec.add_assoc]

structure Prepared (s t : Cpu) : Prop where
  low : Value.trunc .b (t.regs.get .rcx) = if limbOr (limbs s) = 0#64 then 0 else 1
  table : t.regs.get .rdx = s.rip + 0x2245#64
  memory : t.mem = s.mem
  words : limbs t = limbs s
  stack : t.regs.get .rsp = s.regs.get .rsp
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  pc : t.rip = s.rip + 22#64
  live : t.ms = none

theorem gate_prepared (s : Cpu) (live : s.ms = none) : Prepared s (execute prepareGate s) := by
  let c := execute combine s
  have view : Combined s c := combine_effect s live
  have shape : execute prepareGate s = atOrder (checkedLow c) := by
    rw [prepareGate, execute_append]
    change step locateOrder (step nonzero c) = _
    rw [low_effect _ view.live, order_effect _ (show (checkedLow c).ms = none from view.live)]
  rw [shape]
  have reg (r : GPR) (n : r ≠ .rcx) (d : r ≠ .rdx) : (atOrder (checkedLow c)).regs.get r = s.regs.get r := by
    simp only [atOrder, checkedLow, Regs.get_set_ne _ _ _ _ d.symm, Regs.get_set_ne _ _ _ _ n.symm]
    exact view.regs _ n
  refine ⟨?_, ?_, view.memory, ?_, reg _ (by decide) (by decide), reg _ (by decide) (by decide),
    reg _ (by decide) (by decide), ?_, view.live⟩
  · simp only [atOrder, checkedLow, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rcx),
      Regs.get_set_same, low_write, Cc.eval, view.zero]
    by_cases h : limbOr (limbs s) = 0#64 <;> simp [h]
  · simp only [atOrder, checkedLow, Regs.get_set_same, view.pc, BitVec.add_assoc]
    rfl
  · simp only [limbs, reg .r8 (by decide) (by decide), reg .r9 (by decide) (by decide),
      reg .r10 (by decide) (by decide), reg .r11 (by decide) (by decide)]
  · simp only [atOrder, checkedLow, view.pc, BitVec.add_assoc]
    rfl

end Crypto.Secp256k1.ECDH.X86_64
