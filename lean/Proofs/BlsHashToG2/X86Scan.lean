import Proofs.BlsHashToG2.X86Fragments
import Proofs.BlsG2Compress.X86Head

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsG1Double.X86_64 (fold_effect reduceOne)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFp2Sgn0.X86_64 (foldWord)
open Crypto.Poly1305.X86_64 (caller_enter_execution enteredCaller entered_caller_state execute_append move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def scanInit : List Instr :=
  [⟨.lea .q .rcx (fromReg .r14 1608), 7⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩]

def scan : List Instr := scanInit ++ (List.replicate 12 foldWord).flatten

def scanned (s : Cpu) : Cpu := execute scan s


set_option maxHeartbeats 8000000 in
theorem scan_shape (fast : Bool) : checkFragment fast 88 scan = true := by
  cases fast <;> decide +kernel

theorem start_scan (s : Cpu) (live : s.ms = none) :
    execute scanInit s = {s with
      regs := (s.regs.set .rcx (s.regs.get .r14 + 1608#64)).set .rax 0
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 9#64 } := by
  have lea : step ⟨.lea .q .rcx (fromReg .r14 1608), 7⟩ s =
      {s with regs := s.regs.set .rcx (s.regs.get .r14 + 1608#64), rip := s.rip+7#64} := by
    simp [step, Cpu.stopped, live, fromReg, Ea.offset, Cpu.setReg, Cpu.setRip,
      Value.writeView_q, BitVec.add_comm]
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (step ⟨.lea .q .rcx (fromReg .r14 1608), 7⟩ s) = _
  rw [lea, step_xor_reg_reg .d .rax .rax (by exact live)]
  simp [Value.writeView, Value.trunc, BitVec.add_assoc]

structure Scanned (s t : Cpu) : Prop where
  reduced : t.regs.get .rax = ((readLimbs s.mem (s.regs.get .r14 + 1608#64)).orReduce |||
    (readLimbs s.mem (s.regs.get .r14 + 1656#64)).orReduce)
  input : t.regs.get .r14 = s.regs.get .r14
  output : t.regs.get .r13 = s.regs.get .r13
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + 93#64

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem scan_effect (s : Cpu) (live : s.ms = none) : Scanned s (scanned s) := by
  have fold (t : Cpu) (running : t.ms = none) : execute foldWord t = {t with
      regs := (t.regs.set .rax (reduceOne t)).set .rcx (t.regs.get .rcx + 8#64)
      flags := Flags.logic .q (reduceOne t) (t.oracle.bits t.oracle.cursor) t.flags
      oracle := {t.oracle with cursor := t.oracle.cursor+1}
      rip := t.rip+7#64 } := fold_effect t running
  constructor <;>
    simp (config := {decide := true}) [scanned, scan, execute_append, start_scan _ live, fold,
      reduceOne, Regs.get_set_same, Regs.get_set_ne, readLimbs, Words.orReduce, BitVec.add_assoc, BitVec.or_assoc, live]

#print axioms scan_shape
#print axioms start_scan
#print axioms scan_effect

end Crypto.BlsHashToG2.X86_64
