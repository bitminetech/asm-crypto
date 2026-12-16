import Proofs.BlsClearCofactor.ARMArgs

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsClearCofactor.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsClearCofactorImage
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

theorem setup_effect (s : State) (o : Op) :
    let t := runDecoded (setup o) s
    Keeps s t (4 * (setup o).length) ∧ Args (bank s) t o := by
  cases o with
  | signed a b d | add a b d => exact three_args s a b d
  | psi a d | double a d | neg a d => exact two_args s a d
  | psi2 a => exact set0 s a

theorem args_jump (s : State) (off : Word) (o : Op) (l : Locations) (h : Args l s o) :
    Args l (runDecoded [.bl off] s) o := by
  cases o <;> exact h

#print axioms setup_effect
end Crypto.BlsClearCofactor.ARM64
