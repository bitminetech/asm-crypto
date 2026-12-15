import Proofs.BlsFinalExponentiation.X86Invocation

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_memory frame_saved_outside)
open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller caller_enter_execution entered_caller_state execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)

def test : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsi 0)), 3⟩,
   ⟨.bin .cmp .q (.reg .rax) (.imm 2888), 6⟩, ⟨.jcc .ae 10, 2⟩]

def guardCode := callerEnter 8#64 4 ++ test
def smallCode := (capture.drop 10).take 2
def setupCode := capture.drop 12

def guarded (s : Cpu) := execute guardCode s

structure Tested (s : Cpu) (size : Nat) (t : Cpu) : Prop where
  pc : t.rip = s.rip + (if needed ≤ size then 35#64 else 25#64)
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp - 56#64
  memory : t.mem = pushedMemory s 6
  input : t.regs.get .rdi = s.regs.get .rdi
  work : t.regs.get .rsi = s.regs.get .rsi
  dst : t.regs.get .rdx = s.regs.get .rdx

theorem cmp_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.imm 2888), 6⟩ s =
      {s with flags := Flags.sub .q (s.regs.get .rax) 2888 s.flags, rip := s.rip + 6#64} := by
  simp [step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,wellFormed2,Operand.isMem]

theorem test_effect (s : Cpu) (live : s.ms = none) (size : Nat) (fits : size < 2^64)
    (target : X86.canonical (s.rip + 21#64) = true)
    (value : s.mem.readSize .q (s.regs.get .rsi) = BitVec.ofNat 64 size) :
    let t := execute test s
    t.rip = s.rip + (if needed ≤ size then 21#64 else 11#64) ∧
    t.regs = s.regs.set .rax (BitVec.ofNat 64 size) ∧ t.mem = s.mem ∧ t.ms = none := by
  have loaded : step ⟨.mov .q (.reg .rax) (.mem (fromReg .rsi 0)),3⟩ s =
      {s with regs := s.regs.set .rax (BitVec.ofNat 64 size),rip := s.rip + 3#64} := by
    simp [fromReg,step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,
      Cpu.setReg,Cpu.setRip,Ea.addr,Ea.offset,wellFormed2,Operand.isMem,Cpu.readMem,value]
  simp only [test,execute,List.foldl_cons,List.foldl_nil]
  rw [loaded,cmp_effect _ (by exact live),step_jcc _ _ (by exact live) (fun _ => by
    change X86.canonical (s.rip + 3#64 + 6#64 + 2#64 + 10#64) = true
    simpa only [BitVec.add_assoc] using target)]
  have cond : Cc.ae.eval (Flags.sub .q (BitVec.ofNat 64 size) 2888 s.flags) = decide (needed ≤ size) := by
    simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,BitVec.toNat_ofNat,needed]
    rw [Nat.mod_eq_of_lt (show size < 18446744073709551616 from fits)]
    by_cases h : size < 2888 <;> simp [h, show (2888 ≤ size) ↔ ¬ size < 2888 from not_lt.symm]
  simp only [Regs.get_set_same,cond,live]
  split <;> simp_all only [decide_eq_true_eq,BitVec.add_assoc,ite_false,if_pos] <;> exact ⟨rfl,trivial,trivial,trivial⟩

variable [FeatureProfile] {base : Val}

theorem Invocation.wrapper (c : Invocation base) (off : Nat) (fits : off < 468) :
    X86.canonical (c.cpu.rip + BitVec.ofNat 64 off) = true :=
  ((c.placed.execute .wrapper).code off (fits.trans_le code_size)).1

theorem Invocation.pushed (c : Invocation base) (p : Val) (away : ¬(saves c.cpu).Contains p) :
    (pushedMemory c.cpu 6).read p = c.cpu.mem.read p := by
  have valid : (saves c.cpu).Valid :=
    Crypto.HMACSHA256.stackRegion_valid _ _ (Nat.le_trans (by decide : 48 ≤ 3624) c.available)
  have d := caller_outside_delta _ valid p away
  rw [← frame_saved_memory .entry]
  exact frame_saved_outside .entry c.cpu p d

theorem Invocation.header (c : Invocation base) :
    (pushedMemory c.cpu 6).readSize .q (c.cpu.regs.get .rsi) = BitVec.ofNat 64 c.size := by
  rw [← c.extent]
  apply Crypto.BlsFp12CyclotomicPow.X86_64.read64_agree
  intro i
  exact c.pushed _ (fun hit => c.stackWork _ ⟨c.save_inside _ hit,
    caller_region_contains_offset _ c.valid.scratch _ (i.isLt.trans_le c.valid.header)⟩)

theorem Invocation.guard (c : Invocation base) : Tested c.cpu c.size (guarded c.cpu) := by
  rw [guarded,guardCode,execute_append,caller_enter_execution _ _ _ c.live]
  let q := enteredCaller c.cpu 8#64 4
  obtain ⟨live,pc,regs,memory⟩ := entered_caller_state c.cpu 8#64 4
  have target : X86.canonical (q.rip + 21#64) = true := by
    rw [pc,BitVec.add_assoc]
    exact c.wrapper 35 (by decide)
  have value : q.mem.readSize .q (q.regs.get .rsi) = BitVec.ofNat 64 c.size := by
    rw [memory,regs]
    simp (config := {decide := true}) only [Regs.get_set_ne]
    exact c.header
  obtain ⟨ip,state,mem,running⟩ := test_effect q (live.trans c.live) c.size c.valid.representable target value
  refine ⟨?_,running,?_,mem.trans memory,?_,?_,?_⟩
  · rw [ip,pc,BitVec.add_assoc]
    split <;> rfl
  all_goals
    rw [state,regs]
    simp (config := {decide := true}) [Regs.get_set_ne,callerStack,BitVec.sub_sub]

end Crypto.BlsFinalExponentiation.X86_64
