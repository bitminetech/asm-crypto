import Proofs.BlsG1Add.X86ADXScanPath

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5600000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX

open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg.ARM64 (readWords)

inductive Probe where
  | sameS | sameU | secondZero | firstZero

def Probe.compare : Probe → Bool
  | .sameS | .sameU => true
  | _ => false

def Probe.ptr : Probe → GPR
  | .sameS | .sameU => .r13
  | .secondZero => .rbp
  | .firstZero => .rbx

def Probe.offsets : Probe → Val × Val
  | .sameS => (192,240)
  | .sameU => (96,144)
  | _ => (96,0)

def Probe.flag : Probe → GPR
  | .sameS => .r9
  | .sameU => .r10
  | .secondZero => .r11
  | .firstZero => .r8

def Probe.offset : Probe → Nat
  | .sameS => 36
  | .sameU => 167
  | .secondZero => 295
  | .firstZero => 356

def Probe.leaLen (p : Probe) : Nat := if p.compare then if p.offset = 36 then 7 else 4 else 4

def Probe.setup (p : Probe) : List Instr :=
  [⟨.lea .q .rcx (fromReg p.ptr p.offsets.1),p.leaLen⟩] ++
  (if p.compare then [⟨.lea .q .rdx (fromReg p.ptr p.offsets.2),7⟩] else []) ++
  [⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩]

def Probe.finish (p : Probe) : List Instr :=
  [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,
   ⟨.mov .d (.reg p.flag) (.imm 0),6⟩,
   ⟨.cmov .e .q p.flag (.reg .r15),4⟩]

def Probe.body (p : Probe) : List Instr := p.setup ++ repeatScan p.compare 6 ++ p.finish

theorem probe_sites (p : Probe) : checkSelector p.offset p.body = true := by
  cases p <;> decide +kernel

def Probe.left (p : Probe) (s : Cpu) : Val := s.regs.get p.ptr + p.offsets.1
def Probe.right (p : Probe) (s : Cpu) : Val := s.regs.get p.ptr + p.offsets.2

def Probe.answer (p : Probe) (s : Cpu) : Bool :=
  let left := (readWords (byteView s.mem) (p.left s)).value
  if p.compare then left == (readWords (byteView s.mem) (p.right s)).value else left == 0

theorem clear_register (s : Cpu) (dst : GPR) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg dst) (.reg dst),2⟩ s =
      {s with
        regs := s.regs.set dst 0
        rip := s.rip+2#64
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := {s.oracle with cursor := s.oracle.cursor+1}} := by
  rw [step_xor_reg_reg .d dst dst live]
  simp [show Value.trunc .d 0#64 = 0#64 from rfl,show ∀ v, Value.writeView .d v 0#64 = 0#64 from fun _ => rfl]


structure SetupFacts (p : Probe) (s t : Cpu) : Prop where
  memory : t.mem = s.mem
  left : t.regs.get .rcx = p.left s
  right : p.compare = true → t.regs.get .rdx = p.right s
  zero : t.regs.get .rax = 0
  pc : t.rip = s.rip + BitVec.ofNat 64 (if p.compare then p.leaLen+9 else 6)
  live : t.ms = none
  stable : ∀ r : GPR, r ≠ .rcx → r ≠ .rdx → r ≠ .rax → t.regs.get r = s.regs.get r

theorem setup_effect (p : Probe) (s : Cpu) (live : s.ms = none) :
    SetupFacts p s (execute p.setup s) := by
  cases p <;> constructor
  all_goals try intros
  all_goals
    simp (config := {decide := true}) [Probe.setup,Probe.compare,Probe.leaLen,Probe.offset,Probe.ptr,
      Probe.offsets,Probe.left,Probe.right,execute,lea_reg,clear_register,Regs.get_set_same,Regs.get_set_ne,Ne.symm,BitVec.add_assoc,live]
  all_goals try solve | rename_i h; cases h
  all_goals rename_i r hr1 hr2 hr3
  all_goals cases r <;> simp_all [Regs.get_set_ne,Regs.get_set_same]

private theorem result_effect (p : Probe) (s : Cpu) (live : s.ms = none) :
    execute p.finish s =
      {s with
        regs := s.regs.set p.flag (if s.regs.get .rax = 0 then s.regs.get .r15 else 0),
        rip := s.rip+13#64,
        flags := Flags.logic .q (s.regs.get .rax) (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := {s.oracle with cursor := s.oracle.cursor+1}} := by
  have neq : p.flag ≠ .r15 := by cases p <;> decide
  change step ⟨.cmov .e .q p.flag (.reg .r15),4⟩
    (step ⟨.mov .d (.reg p.flag) (.imm 0),6⟩ (step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s)) = _
  rw [step_test_reg_reg .q .rax .rax live]
  simp [step,Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,
    wellFormed2,Operand.isMem,Op.lockIllegal,Operand.locked,Cc.eval,Flags.logic,Flags.fromResult,
    Value.isZero,Value.writeView_q,Value.trunc_q,Value.writeView,Regs.get_set_ne,neq,show Value.trunc .d 0#64 = 0#64 from rfl,
    BitVec.add_assoc]

structure ProbeFacts (p : Probe) (s t : Cpu) : Prop where
  memory : t.mem = s.mem
  pc : t.rip = s.rip + BitVec.ofNat 64 ((if p.compare then p.leaLen+9 else 6) + (if p.compare then 17 else 7)*6+13)
  flag : t.regs.get p.flag = if p.answer s then 1 else 0
  stable : ∀ r : GPR, r ≠ .rcx → r ≠ .rdx → r ≠ .rax → r ≠ .r8 → r ≠ p.flag →
    t.regs.get r = s.regs.get r
  live : t.ms = none

theorem probe_effect (p : Probe) (s : Cpu) (live : s.ms = none) (yes : s.regs.get .r15 = 1) :
    ProbeFacts p s (execute p.body s) := by
  let after := execute p.setup s
  let scanned := execute (repeatScan p.compare 6) after
  have first : SetupFacts p s after := setup_effect p s live
  have middle : ScanFacts p.compare after scanned 6 := scan_facts p.compare after first.live 6
  have last := result_effect p scanned middle.live
  have keep : scanned.regs.get .r15 = 1 := by
    rw [middle.stable _ (by decide) (by decide) (by decide) (by decide),
      first.stable _ (by decide) (by decide) (by decide),yes]
  rw [Probe.body,execute_append,execute_append]
  change ProbeFacts p s (execute p.finish scanned)
  rw [last]
  refine ⟨middle.memory.trans first.memory, ?_, ?_, ?_, middle.live⟩
  · rw [middle.pc, first.pc]
    simp [BitVec.ofNat_add,BitVec.add_assoc]
  · simp only [Regs.get_set_same,keep,middle.accumulator,scan_reduce _ _ first.zero]
    cases comparison : p.compare
    · simp only [comparison,Bool.false_eq_true,if_false,first.memory,first.left,Probe.answer]
      have eq := zero_reduce (readWords (byteView s.mem) (p.left s))
      simpa only [beq_iff_eq] using congrArg (fun k : Bool => if k then (1 : Val) else 0) eq
    · simp only [comparison,if_true,first.memory,first.left,first.right comparison,Probe.answer]
      have eq := equality_reduce (readWords (byteView s.mem) (p.left s)) (readWords (byteView s.mem) (p.right s))
      simpa only [beq_iff_eq] using congrArg (fun k : Bool => if k then (1 : Val) else 0) eq
  · intro r x y z aux flag
    simp only [Regs.get_set_ne _ _ _ _ (Ne.symm flag),middle.stable _ z x y aux,first.stable _ x y z]

theorem probe_data (p : Probe) (a : Authority) (s : Cpu) (live : s.ms = none)
    (left : ∀ i : Fin 6, ReadWord a (p.left s+BitVec.ofNat 64 (8*i.val)))
    (right : p.compare = true → ∀ i : Fin 6, ReadWord a (p.right s+BitVec.ofNat 64 (8*i.val))) :
    DataGrants a p.body s := by
  have first := setup_effect p s live
  rw [Probe.body,data_grants_append,data_grants_append]
  refine ⟨⟨?_,scan_path_grants p.compare a _ first.live 6 (by decide) ?_ ?_⟩,?_⟩
  · cases p
    · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
    · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
    · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
    · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  · rw [first.left]
    exact left
  · intro yes
    rw [first.right yes]
    exact right yes
  · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

end Crypto.BlsG1Add.Standard.X86_64.ADX
