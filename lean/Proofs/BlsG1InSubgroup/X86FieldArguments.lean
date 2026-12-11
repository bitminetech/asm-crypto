import Proofs.BlsG1InSubgroup.X86WrapperCalls

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxRecDepth 16000
set_option maxHeartbeats 14000000

inductive FieldAddress where
  | stack (offset : Val) (width : Nat)
  | point (offset : Val)
  | beta
  deriving Inhabited

private def argument (r b : GPR) (off : Val) (len : Nat) : Instr :=
  ⟨.lea .q r (fromReg b off),len⟩

private theorem argument_step (s : Cpu) (r b : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    step (argument r b off len) s =
      {s with regs := s.regs.set r (s.regs.get b + off), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [argument,step,live,Cpu.stopped,fromReg,Ea.offset,Cpu.setReg,Cpu.setRip,Value.writeView_q,
    BitVec.add_comm]

private def betaArgument (r : GPR) : Instr := ⟨.lea .q r {ripRel := true, disp := 62814#64},7⟩

private theorem beta_step (s : Cpu) (r : GPR) (live : s.ms = none) :
    step (betaArgument r) s =
      {s with regs := s.regs.set r (s.rip + 7#64 + 62814#64), rip := s.rip + 7#64} := by
  simp [betaArgument,step,live,Cpu.stopped,Ea.offset,Cpu.setReg,Cpu.setRip,Value.writeView_q]

def FieldAddress.instruction (addr : FieldAddress) (r : GPR) : Instr :=
  match addr with
  | .stack off width => argument r .rsp off width
  | .point off => if off = 0 then move r .rbx else argument r .rbx off 4
  | .beta => betaArgument r

def FieldAddress.value (addr : FieldAddress) (base : Val) (s : Cpu) : Val :=
  match addr with
  | .stack off _ => s.regs.get .rsp + off
  | .point off => s.regs.get .rbx + off
  | .beta => base + 63048#64

theorem FieldAddress.metadata (addr : FieldAddress) (r : GPR) (s : Cpu) (live : s.ms = none) :
    (step (addr.instruction r) s).ms = none ∧
      (step (addr.instruction r) s).rip = s.rip + BitVec.ofNat 64 (addr.instruction r).len := by
  cases addr with
  | stack off width =>
    simp only [FieldAddress.instruction]
    rw [argument_step _ _ _ _ _ live]
    exact ⟨live,rfl⟩
  | beta =>
    simp only [FieldAddress.instruction]
    rw [beta_step _ _ live]
    exact ⟨live,rfl⟩
  | point off =>
    by_cases zero : off = (0 : Val)
    · simp only [FieldAddress.instruction,if_pos zero]
      rw [move_effect _ _ _ live]
      exact ⟨live,rfl⟩
    · simp only [FieldAddress.instruction,if_neg zero]
      rw [argument_step _ _ _ _ _ live]
      exact ⟨live,rfl⟩

theorem FieldAddress.no_access (addr : FieldAddress) (r : GPR) (s : Cpu) :
    Crypto.P256.ModAdd.X86_64.dataAccesses s (addr.instruction r) = some [] := by
  cases addr with
  | stack off width => rfl
  | beta => rfl
  | point off =>
    by_cases zero : off = 0 <;> simp only [FieldAddress.instruction,zero,if_true,if_false] <;> rfl

def fieldOperands (site : Fin 10) : FieldAddress × FieldAddress × FieldAddress :=
  [(.stack 96 5,.stack 96 5,.stack 144 8),
   (.point 96,.point 96,.stack 192 8),
   (.point 0,.beta,.stack 240 8),
   (.stack 240 8,.stack 144 8,.stack 288 8),
   (.stack 0 4,.stack 192 8,.stack 240 8),
   (.stack 144 8,.stack 96 5,.stack 240 8),
   (.stack 192 8,.point 96,.stack 144 8),
   (.point 48,.stack 240 8,.stack 192 8),
   (.stack 48 5,.stack 144 8,.stack 240 8),
   (.stack 192 8,.stack 240 8,.stack 144 8)][site.val]!

def fieldCallSite (site : Fin 10) : Fin 12 := ⟨site.val + 2, by omega⟩

def fieldSetup (site : Fin 10) : List Instr :=
  let (left,right,out) := fieldOperands site
  [left.instruction .rdi,right.instruction .rsi,out.instruction .rdx]

def fieldSetupOffset (site : Fin 10) : Nat :=
  [180,203,224,247,276,430,456,481,506,532][site.val]!

theorem field_arguments_decoded (adx : Bool) : ∀ site : Fin 10,
    ((fieldSetup site).foldl (fun (ok,off) op =>
      (ok && decide (wrapperAt adx off = some op),off+op.len))
      (true,fieldSetupOffset site)) = (true,callOffset adx (fieldCallSite site)) := by
  cases adx <;> decide +kernel

theorem field_arguments (adx : Bool) (site : Fin 10) (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (fieldSetupOffset site)) :
    let q := execute (fieldSetup site) s
    let (left,right,out) := fieldOperands site
    q.regs.get .rdi = left.value base s ∧ q.regs.get .rsi = right.value base s ∧
    q.regs.get .rdx = out.value base s ∧ q.regs.get .rsp = s.regs.get .rsp ∧
    q.rip = base + BitVec.ofNat 64 (callOffset adx (fieldCallSite site)) ∧
    q.ms = none ∧ q.mem = s.mem := by
  fin_cases site <;> cases adx <;>
    simp (config := {decide := true}) [fieldSetup, fieldOperands, FieldAddress.instruction,
      FieldAddress.value, fieldSetupOffset, callOffset, fieldCallSite,
      Crypto.BlsG1InSubgroup.Image.x86Calls,Crypto.BlsG1InSubgroup.Image.x86ADXCalls,
      execute,move_effect,argument_step,beta_step,live,pc,
      Regs.get_set_ne,BitVec.add_assoc]

#print axioms field_arguments_decoded
#print axioms field_arguments

theorem FieldAddress.keeps (addr : FieldAddress) (dst r : GPR) (s : Cpu)
    (live : s.ms = none) (outside : dst ≠ r) :
    (step (addr.instruction dst) s).regs.get r = s.regs.get r := by
  cases addr with
  | stack off width =>
    simp only [FieldAddress.instruction]
    rw [argument_step _ _ _ _ _ live, Regs.get_set_ne _ _ _ _ outside]
  | beta =>
    simp only [FieldAddress.instruction]
    rw [beta_step _ _ live, Regs.get_set_ne _ _ _ _ outside]
  | point off =>
    by_cases zero : off = (0 : Val)
    · simp only [FieldAddress.instruction,if_pos zero]
      rw [move_effect _ _ _ live, Regs.get_set_ne _ _ _ _ outside]
    · simp only [FieldAddress.instruction,if_neg zero]
      rw [argument_step _ _ _ _ _ live, Regs.get_set_ne _ _ _ _ outside]

end Crypto.BlsG1InSubgroup.X86_64
