import Proofs.BlsG2InSubgroup.ARMArgs

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

def Args (l : Locations) (s : State) : Op → Prop
  | .signed a b d | .add a b d =>
      s.readReg64 .x0 = l a ∧ s.readReg64 .x1 = l b ∧ s.readReg64 .x2 = l d
  | .psi a d | .double a d | .neg a d => s.readReg64 .x0 = l a ∧ s.readReg64 .x1 = l d
  | .psi2 a => s.readReg64 .x0 = l a

theorem two_args (s : State) (a b : Slot) :
    let t := runDecoded [arg .x0 a,arg .x1 b] s
    Keeps s t 8 ∧ t.readReg64 .x0 = bank s a ∧ t.readReg64 .x1 = bank s b := by
  obtain ⟨first,h⟩ := set0 s a
  obtain ⟨second,h0,h1⟩ := set1 (runDecoded [arg .x0 a] s) b
  rw [first.bank_eq] at h1
  exact ⟨first.trans second,h0.trans h,h1⟩

theorem three_args (s : State) (a b d : Slot) :
    let t := runDecoded [arg .x0 a,arg .x1 b,arg .x2 d] s
    Keeps s t 12 ∧ t.readReg64 .x0 = bank s a ∧ t.readReg64 .x1 = bank s b ∧
    t.readReg64 .x2 = bank s d := by
  obtain ⟨first,h,k⟩ := two_args s a b
  obtain ⟨second,h0,h1,h2⟩ := set2 (runDecoded [arg .x0 a,arg .x1 b] s) d
  rw [first.bank_eq] at h2
  exact ⟨first.trans second,h0.trans h,h1.trans k,h2⟩

def provision (o : Op) (s : State) : State :=
  match o with
  | .psi .. => {s with sp := s.sp - 288#64}
  | _ => s

theorem provision_bank (o : Op) (s : State) : bank (provision o s) = bank s := by
  cases o <;> rfl

theorem provision_pc (o : Op) (s : State) : (provision o s).pc = s.pc := by
  cases o <;> rfl

theorem provision_mem (o : Op) (s : State) : (provision o s).mem = s.mem := by
  cases o <;> rfl

theorem provision_status (o : Op) (s : State) : (provision o s).status = s.status := by
  cases o <;> rfl

theorem provision_read (o : Op) (s : State) (r : Arm64.Reg) (ne : r ≠ .sp) :
    (provision o s).readReg64 r = s.readReg64 r := by
  cases o <;> cases r <;> first | rfl | contradiction

def reserve : Instr := .addSubImm .W64 .SUB .sp .sp 288 false

theorem reserve_keeps (s : State) (a d : Slot) :
    Keeps (provision (.psi a d) s) (runDecoded [reserve] s) 4 := by
  constructor <;> simp (config := {decide := true}) [provision,reserve,runDecoded,
      Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,State.readReg,State.readReg64,
      State.writeReg,State.writeReg64,State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,
      Crypto.ARM64.Imported.addWithCarry64_add]
  exact Crypto.ARM64.Imported.addWithCarry64_sub s.sp 288#64

theorem setup_effect (s : State) (o : Op) :
    let t := runDecoded (setup o) s
    Keeps (provision o s) t (4 * (setup o).length) ∧ Args (bank s) t o := by
  cases o with
  | signed a b d | add a b d => exact three_args s a b d
  | double a d | neg a d => exact two_args s a d
  | psi2 a => exact set0 s a
  | psi a d =>
    have x := reserve_keeps s a d
    obtain ⟨y,h0,h1⟩ := two_args (runDecoded [reserve] s) a d
    rw [x.bank_eq,provision_bank] at h0 h1
    exact ⟨x.trans y,h0,h1⟩


theorem args_jump (s : State) (off : Word) (o : Op) (l : Locations) (h : Args l s o) :
    Args l (runDecoded [.bl off] s) o := by
  cases o <;> exact h

#print axioms setup_effect
end Crypto.BlsG2InSubgroup.ARM64
