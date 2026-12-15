import Proofs.BlsG2Add.X86Decode
import Proofs.BlsG2Double.X86Linked

set_option autoImplicit false
set_option maxRecDepth 15000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (MemoryEffect ObservedByte ReadsAgree platformState)
open Crypto.X86_64.Linked (Family)

inductive MaskForm : Instr → Prop where
  | test (r : GPR) : MaskForm (setZero r)
  | extend (r : GPR) : MaskForm (extendZero r)
  | negate (r : GPR) : MaskForm (negateMask r)
  | invert (r : GPR) (width : Nat) : MaskForm ⟨.un .not .q (.reg r),width⟩

inductive Form : Unit → Instr → Prop where
  | shared {i : Instr} : BlsG1Double.X86_64.Form .wrapper i → Form () i
  | mask {i : Instr} : MaskForm i → Form () i

def access (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .setcc .e (.reg _ false) => some []
  | .un .neg .q (.reg _ false) => some []
  | .un .not .q (.reg _ false) => some []
  | _ => BlsG2Double.X86_64.wrapperAccesses s i

theorem shared_access {i : Instr} (h : BlsG1Double.X86_64.Form .wrapper i) (s : Cpu) :
    access s i = BlsG2Double.X86_64.wrapperAccesses s i := by
  cases h with
  | call => rfl
  | wrapper form _ =>
    cases form with
    | scalar safe =>
      obtain ⟨op,n⟩ := i
      obtain ⟨kind,eq⟩ := safe
      change op = kind.op at eq
      subst op
      cases kind <;> try rfl
      rename_i increment _ _ _
      cases increment <;> rfl
    | select _ _ _ _ _ shape => subst i; rfl
    | selectRegister _ _ _ _ shape => subst i; rfl

private theorem MaskForm.frames {i : Instr} (h : MaskForm i) (s : Cpu) (m : Mem) (live : s.ms = none) :
    (step i s).mem = s.mem ∧ step i {s with mem := m} = {(step i s) with mem := m} ∧
      platformState (step i s) = platformState s := by
  cases h <;> simp [setZero,extendZero,negateMask,step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,
    Cpu.setReg,Cpu.setRip,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setFlags,platformState,Flags.neg,Flags.fromResult]

def family (base : Val) : Family Unit where
  bytes := fun _ => selectedInstructions
  address := fun _ => base
  decoder := fun _ => decodeChunk
  form := Form
  observes := fun _ => access
  observes_overlay r s m i := by
    unfold access
    cases i.op <;> try exact (BlsG2Double.X86_64.family base).observes_overlay () s m i
    all_goals split <;> first | rfl | exact (BlsG2Double.X86_64.family base).observes_overlay () s m i
  memory_effect := by
    intro r i shape s m data live seen reads
    cases shape with
    | shared form =>
      rw [shared_access form] at seen
      exact (BlsG2Double.X86_64.family base).memory_effect (r := ()) form s m data live seen reads
    | mask form =>
      obtain ⟨mem,overlay,_⟩ := form.frames s m live
      exact ⟨.none,fun _ h => h.elim,mem,overlay⟩
  platform := by
    intro r i shape s live
    cases shape with
    | shared form => exact (BlsG2Double.X86_64.family base).platform (r := ()) form s live
    | mask form => exact (form.frames s s.mem live).2.2

end Crypto.BlsG2Add.X86_64
