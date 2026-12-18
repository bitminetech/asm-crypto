import Proofs.BlsFp2Sgn0.X86Entry
import Proofs.BlsFp2Sgn0.X86Middle

namespace Crypto.BlsFp2Sgn0.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (fold_effect reduceOne lea_from)

def scanned (s : Cpu) := execute scanCode (execute startRead s)

structure ScanFinish (s t : Cpu) : Prop where
  reduced : t.regs.get .rax = (readLimbs s.mem (s.regs.get .rsp)).orReduce
  parity : t.regs.get .r12 = parityBit (readLimbs s.mem (s.regs.get .rsp))
  memory : t.mem = s.mem
  kept (r : GPR) : r ≠ .rax → r ≠ .rcx → r ≠ .r12 → t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip + 56#64

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem scan_finish (s : Cpu) (live : s.ms = none) : ScanFinish s (scanned s) := by
  let initial := execute startRead s
  have facts : ScanStart s initial := scan_start s live
  have unpack : scanCode =
      foldWord ++ (foldWord ++ (foldWord ++ (foldWord ++ (foldWord ++ foldWord)))) := rfl
  have sameFold : Crypto.BlsFp2SignBit.X86_64.StandardCall.foldWord = foldWord := rfl
  have advance (u : Cpu) (running : u.ms = none) := sameFold ▸ fold_effect u running
  change ScanFinish s (execute scanCode initial)
  constructor
  · simp (config := {decide := true}) [unpack, execute_append, advance, reduceOne, facts.live, facts.cursor,
      facts.accumulator, facts.memory, Regs.get_set_same, Regs.get_set_ne, readLimbs, Words.orReduce,
      BitVec.add_assoc, BitVec.or_assoc]
  · simp (config := {decide := true}) [unpack, execute_append, advance, facts.live, Regs.get_set_ne, facts.parity]
  · simp [unpack, execute_append, advance, facts.live, facts.memory]
  · intro r na nc np
    simp [unpack, execute_append, advance, Regs.get_set_ne, Ne.symm na, Ne.symm nc,
      facts.live, facts.kept r na nc np]
  · simp [unpack, execute_append, advance, facts.live]
  · simp [unpack, execute_append, advance, facts.live, facts.pc, BitVec.add_assoc]

def conditionWord (s : Cpu) : Val := if s.flags.zf then 1#64 else 0#64

theorem mark_zero (s : Cpu) (live : s.ms = none) : step setZero s = {s with
    regs := s.regs.set .rax (Value.writeView .b (s.regs.get .rax) (conditionWord s))
    rip := s.rip + 3#64} := by
  simp [setZero, conditionWord, step, Cpu.stopped, live, Cc.eval, Cpu.writeOperand, Cpu.setReg, Cpu.setRip]

theorem widen_zero (s : Cpu) (live : s.ms = none) : step widenZero s = {s with
    regs := s.regs.set .r13 (Value.trunc .b (s.regs.get .rax))
    rip := s.rip + 4#64} := by
  simp [widenZero, step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Value.writeView, Value.trunc]
  congr 1
  simp only [Value.zext, Value.trunc, Size.mask]
  bv_kernel

theorem low_byte (w : Val) (flag : Bool) :
    Value.trunc .b (Value.writeView .b w (if flag then 1#64 else 0#64)) =
      (if flag then 1#64 else 0#64) := by
  cases flag <;> simp [Value.writeView, Value.trunc] <;> bv_kernel

def prepared (s : Cpu) := execute beforeSecond s

structure Prepared (s t : Cpu) : Prop where
  parity : t.regs.get .r12 = parityBit (readLimbs s.mem (s.regs.get .rsp))
  zero : t.regs.get .r13 = zeroBit (readLimbs s.mem (s.regs.get .rsp))
  scratch : t.regs.get .rsi = s.regs.get .rsp
  source : t.regs.get .rdi = s.regs.get .rbp + 48#64
  output : t.regs.get .rbx = s.regs.get .rbx
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + 74#64

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8500000 in
theorem prepare_effect (s : Cpu) (live : s.ms = none) : Prepared s (prepared s) := by
  have scan := scan_finish s live
  let tested := step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (scanned s)
  have test := step_test_reg_reg (s := scanned s) (len := 3) .q .rax .rax (show Live (scanned s) from scan.live)
  have testLive : tested.ms = none := (congrArg Cpu.ms test).trans scan.live
  let marked := step setZero tested
  have mark := mark_zero tested testLive
  have markLive : marked.ms = none := (congrArg Cpu.ms mark).trans testLive
  have wider := widen_zero marked markLive
  unfold prepared
  rw [beforeSecond_split, execute_append, execute_append, execute_append]
  change Prepared s (execute (arguments 48) (step widenZero marked))
  rw [wider]
  dsimp only [marked]
  rw [mark]
  dsimp only [tested]
  rw [test]
  constructor <;> simp (config := {decide := true}) [arguments, execute, lea_from, scan.live,
    Regs.get_set_same, Regs.get_set_ne, scan.parity, scan.reduced, scan.memory, scan.pc, scan.kept,
    conditionWord, Flags.logic, Flags.fromResult, Value.isZero, Cpu.getReg, Value.trunc_q, low_byte, zeroBit,
    BitVec.add_assoc]
  split <;> decide +kernel

end Crypto.BlsFp2Sgn0.X86_64
