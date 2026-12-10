import Proofs.BlsG1InSubgroup.RISCVWrapperCalls
import Proofs.ModularAdd.RISCVAccess

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvBetaDelta riscvInstructions riscvMulFieldDelta riscvAddFieldDelta riscvCalls)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.AES128CTR.RISCV64 (runDecoded run_core run_append DataGrants data_grants_append observations)
open Crypto.Poly1305.RISCV64 (Op scalar execute)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def copy (dst src : Reg) : Op := scalar (.add dst 0 src) 2

private def add (dst src : Reg) (offset : Addr) (width : Nat) : Op :=
  scalar (.addi dst src offset) width

structure FieldSite where
  start : Nat
  offset : Addr
  left : Addr → CPU → Addr
  right : Addr → CPU → Addr
  output : CPU → Addr
  operations : List Op

private def stack (offset : Addr) (s : CPU) : Addr := s.reg 2 + offset
private def input (offset : Addr) (s : CPU) : Addr := s.reg 9 + offset

def fieldSite (i : Fin 10) : FieldSite :=
  match i.val with
  | 0 => ⟨44, 120, fun _ => stack 96, fun _ => stack 96, stack 144,
      [add 10 2 96 2, add 11 2 96 2, add 12 2 144 2]⟩
  | 1 => ⟨48, 130, fun _ => input 96, fun _ => input 96, stack 192,
      [add 10 9 96 4, add 11 9 96 4, add 12 2 192 2]⟩
  | 2 => ⟨52, 144, fun _ => input 0, fun base _ => base + BitVec.ofInt 64 riscvBetaDelta, stack 240,
      [copy 10 9, scalar (.auipc 11 36864) 4, add 11 11 (-50#64) 4, add 12 2 240 2]⟩
  | 3 => ⟨57, 160, fun _ => stack 240, fun _ => stack 144, stack 288,
      [add 10 2 240 2, add 11 2 144 2, add 12 2 288 2]⟩
  | 4 => ⟨61, 170, fun _ => stack 0, fun _ => stack 192, stack 240,
      [copy 10 2, add 11 2 192 2, add 12 2 240 2]⟩
  | 5 => ⟨79, 226, fun _ => stack 144, fun _ => stack 96, stack 240,
      [add 10 2 144 2, add 11 2 96 2, add 12 2 240 2]⟩
  | 6 => ⟨83, 236, fun _ => stack 192, fun _ => input 96, stack 144,
      [add 10 2 192 2, add 11 9 96 4, add 12 2 144 2]⟩
  | 7 => ⟨87, 248, fun _ => input 48, fun _ => stack 240, stack 192,
      [add 10 9 48 4, add 11 2 240 2, add 12 2 192 2]⟩
  | 8 => ⟨91, 260, fun _ => stack 48, fun _ => stack 144, stack 240,
      [add 10 2 48 2, add 11 2 144 2, add 12 2 240 2]⟩
  | _ => ⟨95, 270, fun _ => stack 192, fun _ => stack 240, stack 144,
      [add 10 2 192 2, add 11 2 240 2, add 12 2 144 2]⟩

def fieldArguments (i : Fin 10) : List Crypto.AES128CTR.RISCV64.Op :=
  wrapperSpan (fieldSite i).start (fieldSite i).operations.length

theorem field_arguments_code (i : Fin 10) :
    fieldArguments i = (fieldSite i).operations.map .core := by
  fin_cases i <;> decide +kernel

structure FieldArguments (i : Fin 10) (base : Addr) (s out : CPU) : Prop where
  left : out.reg 10 = (fieldSite i).left base s
  right : out.reg 11 = (fieldSite i).right base s
  output : out.reg 12 = (fieldSite i).output s
  stack : out.reg 2 = s.reg 2
  memory : out.mem = s.mem

theorem field_arguments (i : Fin 10) (base : Addr) (s : CPU)
    (pc : s.pc = base + (fieldSite i).offset) :
    FieldArguments i base s (runDecoded (fieldArguments i) s) := by
  rw [field_arguments_code, run_core]
  fin_cases i <;> constructor <;> simp (config := {decide := true}) [
    fieldSite, stack, input, execute, copy, add, Op.step, scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg, riscvBetaDelta, BitVec.add_assoc, pc]

def fieldStackAddress (s : CPU) (p : Addr) : Prop :=
  ∃ offset : Nat, offset + 48 ≤ 336 ∧ offset % 8 = 0 ∧ p = s.reg 2#5 + BitVec.ofNat 64 offset

def fieldPointAddress (s : CPU) (p : Addr) : Prop :=
  ∃ offset : Nat, offset + 48 ≤ 144 ∧ offset % 8 = 0 ∧ p = s.reg 9#5 + BitVec.ofNat 64 offset

theorem field_address_cases (i : Fin 10) (base : Addr) (s : CPU) :
    (fieldStackAddress s ((fieldSite i).left base s) ∨ fieldPointAddress s ((fieldSite i).left base s)) ∧
    (fieldStackAddress s ((fieldSite i).right base s) ∨ fieldPointAddress s ((fieldSite i).right base s) ∨
      (fieldSite i).right base s = base + BitVec.ofInt 64 riscvBetaDelta) ∧
    fieldStackAddress s ((fieldSite i).output s) := by
  have work (off : Nat) (fits : off + 48 ≤ 336) (aligned : off % 8 = 0) :
      fieldStackAddress s (s.reg 2#5 + BitVec.ofNat 64 off) := ⟨off,fits,aligned,rfl⟩
  have input (off : Nat) (fits : off + 48 ≤ 144) (aligned : off % 8 = 0) :
      fieldPointAddress s (s.reg 9#5 + BitVec.ofNat 64 off) := ⟨off,fits,aligned,rfl⟩
  fin_cases i
  · exact ⟨.inl (work 96 (by decide) (by decide)), .inl (work 96 (by decide) (by decide)), work 144 (by decide) (by decide)⟩
  · exact ⟨.inr (input 96 (by decide) (by decide)), .inr (.inl (input 96 (by decide) (by decide))), work 192 (by decide) (by decide)⟩
  · exact ⟨.inr (input 0 (by decide) (by decide)), .inr (.inr rfl), work 240 (by decide) (by decide)⟩
  · exact ⟨.inl (work 240 (by decide) (by decide)), .inl (work 144 (by decide) (by decide)), work 288 (by decide) (by decide)⟩
  · refine ⟨.inl ?_, .inl (work 192 (by decide) (by decide)), work 240 (by decide) (by decide)⟩
    exact ⟨0,by decide,by decide,rfl⟩
  · exact ⟨.inl (work 144 (by decide) (by decide)), .inl (work 96 (by decide) (by decide)), work 240 (by decide) (by decide)⟩
  · exact ⟨.inl (work 192 (by decide) (by decide)), .inr (.inl (input 96 (by decide) (by decide))), work 144 (by decide) (by decide)⟩
  · exact ⟨.inr (input 48 (by decide) (by decide)), .inl (work 240 (by decide) (by decide)), work 192 (by decide) (by decide)⟩
  · exact ⟨.inl (work 48 (by decide) (by decide)), .inl (work 144 (by decide) (by decide)), work 240 (by decide) (by decide)⟩
  · exact ⟨.inl (work 192 (by decide) (by decide)), .inl (work 240 (by decide) (by decide)), work 144 (by decide) (by decide)⟩

def fieldCallOffset (i : Fin 10) : Nat := riscvCalls[i.val + 2]!

def fieldTarget (i : Fin 10) : Int := if i.val = 9 then riscvAddFieldDelta else riscvMulFieldDelta

def fieldLaunch (i : Fin 10) : List Crypto.AES128CTR.RISCV64.Op :=
  fieldArguments i ++ [linkedCall (fieldTarget i) (fieldCallOffset i)]

theorem field_launch_checked (i : Fin 10) :
    checkFragment riscvInstructions (fieldSite i).offset.toNat (fieldLaunch i) = true := by
  fin_cases i <;> decide +kernel

theorem field_ready_pc (i : Fin 10) (base : Addr) (s : CPU)
    (pc : s.pc = base + (fieldSite i).offset) :
    (runDecoded (fieldArguments i) s).pc = base + BitVec.ofNat 64 (fieldCallOffset i) := by
  rw [field_arguments_code, run_core]
  fin_cases i <;> simp (config := {decide := true}) [
    fieldSite, fieldCallOffset, riscvCalls, execute, copy, add, Op.step, scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg, pc, BitVec.add_assoc]

theorem field_launch_grants (i : Fin 10) (s : CPU) : DataGrants (fieldLaunch i) s := by
  rw [fieldLaunch,data_grants_append]
  refine ⟨?_,call_data _ _ _⟩
  rw [field_arguments_code]
  fin_cases i <;> repeat' constructor

structure FieldEntry (i : Fin 10) (base : Addr) (s out : CPU) : Prop extends FieldArguments i base s out where
  pc : out.pc = base + BitVec.ofInt 64 (fieldTarget i)
  link : out.reg 1 = base + BitVec.ofNat 64 (fieldCallOffset i + 4)

theorem field_entry (i : Fin 10) (base : Addr) (s : CPU)
    (pc : s.pc = base + (fieldSite i).offset) :
    FieldEntry i base s (runDecoded (fieldLaunch i) s) := by
  have setup := field_arguments i base s pc
  obtain ⟨target,link,sp,left,right,out,mem⟩ := call_effect _ base (fieldTarget i) (fieldCallOffset i)
    (field_ready_pc i base s pc)
  rw [fieldLaunch,run_append]
  exact ⟨⟨left.trans setup.left,right.trans setup.right,out.trans setup.output,
    sp.trans setup.stack,mem.trans setup.memory⟩,target,link⟩

theorem field_launch_preserves (i : Fin 10) (s : CPU) (r : Reg)
    (link : r ≠ 1#5) (left : r ≠ 10#5) (right : r ≠ 11#5) (output : r ≠ 12#5) :
    (runDecoded (fieldLaunch i) s).reg r = s.reg r := by
  rw [fieldLaunch,run_append,field_arguments_code,run_core]
  have reg_with_regs (q : CPU) (pc : Addr) (mem : Arm64.Memory) : (CPU.mk pc q.regs mem).reg r = q.reg r := rfl
  fin_cases i <;>
    simp [fieldSite, execute, copy, add, Op.step, scalar, linkedCall, runDecoded,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance,
      Crypto.RISCV64.pc_put,reg_with_regs]
  all_goals by_cases z : r = 0#5 <;> simp_all
  all_goals exact (Crypto.RISCV64.reg_zero s).symm

open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked sized_phase_public publicPath)

theorem field_launch_public (i : Fin 10) {s t : CPU} (pc : s.pc = t.pc) :
    observations (fieldLaunch i) s = observations (fieldLaunch i) t := by
  have checked : sizedPhaseChecked 0 [] [] (fieldLaunch i) = true := by fin_cases i <;> decide +kernel
  have straight : publicPath (fieldLaunch i) = true := by fin_cases i <;> decide +kernel
  apply sized_phase_public checked straight pc
  intro r found
  change r ∈ ([] : List Reg) at found
  contradiction

theorem field_addresses_public (i : Fin 10) (base : Addr) {s t : CPU}
    (stk : s.reg 2#5 = t.reg 2#5) (point : s.reg 9#5 = t.reg 9#5) :
    (fieldSite i).left base s = (fieldSite i).left base t ∧
    (fieldSite i).right base s = (fieldSite i).right base t ∧
    (fieldSite i).output s = (fieldSite i).output t := by
  fin_cases i <;> simp [fieldSite,stack,input,stk,point]

#print axioms field_addresses_public
#print axioms field_launch_public
#print axioms field_launch_preserves
#print axioms field_launch_checked
#print axioms field_launch_grants
#print axioms field_entry
#print axioms field_address_cases
#print axioms field_arguments

end Crypto.BlsG1InSubgroup.RISCV64
