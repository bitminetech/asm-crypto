import Proofs.BlsFastAggregateVerifyCached.Zero
import Proofs.BlsFastAggregateVerifyCached.X86Next
import Proofs.BlsG1Double.X86Select

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Scan

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (Words)
open Crypto.Poly1305.X86_64 (loadWord saveWord execute_append load_word_effect save_word_effect)

open Crypto.BlsG1Double.X86_64 (testWord fold_effect reduceOne)
open Crypto.Poly1305.X86_64 (lea_word_effect leaWord)
def scanInit : List Instr := [leaWord .rcx .rsp 96 5, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]
def scanCode : List Instr := scanInit ++ (List.replicate 6 testWord).flatten
def compare : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def zeroTest := scanCode ++ [compare]
def scanned (s : Cpu) := execute scanCode s

structure ScanFacts (s : Cpu) : Prop where
  reduced : (scanned s).regs.get .rax = (readLimbs s.mem (s.regs.get .rsp + 96#64)).orReduce
  memory : (scanned s).mem = s.mem
  kept (r : GPR) (na : r ≠ .rax) (nc : r ≠ .rcx) : (scanned s).regs.get r = s.regs.get r
  direction : (scanned s).flags.df = s.flags.df
  live : (scanned s).ms = none
  pc : (scanned s).rip = s.rip + 49#64

theorem start_effect (s : Cpu) (live : s.ms = none) :
    execute scanInit s = {s with
      regs := (s.regs.set .rcx (s.regs.get .rsp + 96#64)).set .rax 0
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 7#64} := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
    (step (leaWord .rcx .rsp 96 5) s) = _
  rw [lea_word_effect _ _ _ _ _ live, step_xor_reg_reg .d .rax .rax (by exact live)]
  simp [Value.writeView, Value.trunc, BitVec.add_assoc]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 7000000 in
theorem scan_effect (s : Cpu) (live : s.ms = none) : ScanFacts s := by
  constructor
  · simp (config := {decide := true}) [scanned, scanCode, execute_append, start_effect _ live,
      fold_effect, reduceOne, Regs.get_set_same, Regs.get_set_ne, readLimbs, Words.orReduce,
      BitVec.add_assoc, BitVec.or_assoc, live]
  · simp [scanned, scanCode, execute_append, start_effect _ live, fold_effect, live]
  · intro r na nc
    simp [scanned, scanCode, execute_append, start_effect _ live, fold_effect, live,
      Regs.get_set_ne, Ne.symm na, Ne.symm nc]
  · simp [scanned, scanCode, execute_append, start_effect _ live, fold_effect, live, Flags.logic, Flags.fromResult]
  · simp [scanned, scanCode, execute_append, start_effect _ live, fold_effect, live]
  · simp [scanned, scanCode, execute_append, start_effect _ live, fold_effect, live, BitVec.add_assoc]

theorem zero_flag (s : Cpu) (live : s.ms = none) :
    (execute zeroTest s).flags.zf = ((readLimbs s.mem (s.regs.get .rsp+96#64)).orReduce == 0#64) := by
  have scan := scan_effect s live
  rw [zeroTest, execute_append]
  change (step compare (scanned s)).flags.zf = _
  unfold compare
  rw [step_test_reg_reg (s := scanned s) (len := 3) .q .rax .rax (show Live (scanned s) from scan.live)]
  simp [Flags.logic, Flags.fromResult, Cpu.getReg, Value.isZero, scan.reduced]


def gate : Instr := ⟨.jcc .e 36#64,2⟩
theorem checked (fast : Bool) : checkFragment fast 916 (zeroTest ++ [gate]) = true := by
  cases fast <;> decide +kernel

#print axioms start_effect
#print axioms scan_effect
#print axioms zero_flag
#print axioms checked

end Crypto.BlsFastAggregateVerifyCached.X86_64.Scan
