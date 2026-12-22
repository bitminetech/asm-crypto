import Proofs.HMACSHA256.ARM64FinishPlatform
import Proofs.Secp256k1Verify.ARMInterleave
import Proofs.Secp256k1PointMul.ARMPlatform
import Proofs.Secp256k1PointAffine.ARMPlatform
import Proofs.Secp256k1LiftX.ARMPlatform
import Proofs.Poly1305.ARM64LinkedABI

namespace Crypto.Secp256k1.Verify.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (ModeledCPUABI)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters decoded_register_frame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (NativeABIFields modeled_abi_from_saved call_state platformRegister)

set_option maxRecDepth 60000
set_option maxHeartbeats 36000000

private def mainImage (base : BitVec 64) := program base ()

private def keepsPlatformRegister (r : Nat) : Bool := r == 18
private def directCall : Instr → Bool
  | .bl _ => true
  | _ => false

private def preservesPlatform (op : Instr) : Bool :=
  (preservesRegisters keepsPlatformRegister op || directCall op)

private theorem all_instructions :
    ∀ n : Fin ((mainImage 0#64).code.length / 4),
    ((((mainImage 0#64).readWordOff (4 * n.val)).bind Arm64.decode).map preservesPlatform).getD false = true := by
  decide +kernel

private theorem loaded_instruction {base : BitVec 64} {pc : BitVec 64} {op : Instr}
    (site : (mainImage base).fetch pc = some op) : preservesPlatform op = true := by
  let image := mainImage base
  let off := (pc - image.base).toNat
  unfold Arm64.Program.fetch at site
  split at site
  · contradiction
  · change ((image.readWordOff off).bind Arm64.decode) = some op at site
    obtain ⟨word, existsWord, _⟩ := Option.bind_eq_some_iff.mp site
    have room : off % 4 = 0 ∧ off + 4 ≤ image.code.length := by
      unfold Arm64.Program.readWordOff at existsWord
      split at existsWord
      · contradiction
      · rename_i aligned
        split at existsWord
        · rename_i a b c d rest shape
          have size := congrArg List.length shape
          change (image.code.drop off).length = _ at size
          simp only [List.length_drop, List.length_cons] at size
          exact ⟨by simpa only [not_not] using aligned, by omega⟩
        · contradiction
    have width : image.code = (mainImage 0#64).code := rfl
    have bound : off / 4 < (mainImage 0#64).code.length / 4 := by rw [← width]; omega
    have position : 4 * (off / 4) = off := by omega
    have checked := all_instructions ⟨off / 4, bound⟩
    change ((((mainImage 0#64).readWordOff (4 * (off / 4))).bind Arm64.decode).map preservesPlatform).getD false = true at checked
    rw [position] at checked
    have wordSame : (mainImage 0#64).readWordOff off = image.readWordOff off := by
      unfold Arm64.Program.readWordOff
      rw [width]
    rw [wordSame, site] at checked
    exact checked

private theorem instruction_frame (s : State) (op : Instr) (allowed : preservesPlatform op = true) :
    NativeABIFields s (Crypto.ChaCha20.ARM64.execute op s) := by
  simp only [preservesPlatform, Bool.or_eq_true] at allowed
  rcases allowed with normal | call
  · have frame : RegisterFrame keepsPlatformRegister s (Crypto.ChaCha20.ARM64.execute op s) :=
      decoded_register_frame keepsPlatformRegister [op] s (by simp only [List.all_cons, List.all_nil, normal, Bool.and_self])
    exact ⟨frame.regs 18 (by decide), frame.vectors, frame.fpsr, frame.threadPointer⟩
  · unfold directCall at call
    split at call
    · rw [call_state]
      refine ⟨?_, rfl, rfl, rfl⟩
      simp [platformRegister, Arm64.Reg.lr, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
    · contradiction

open Crypto.HMACSHA256.ARM64 (FinishPlatform)
open PointAdd.ARM64 (fieldCode fieldRun)

private theorem platform_of_fields {s t : State} (h : NativeABIFields s t) : FinishPlatform s t :=
  ⟨h.platform,fun r _ _ => congrArg (fun v => v.read r) h.vectors,h.fpsr,h.tls⟩

theorem caller_platform {base s t events}
    (p : LinkedExecution (program base) s events t) : FinishPlatform s t := by
  induction p with
  | nil => exact .refl _
  | @step before _ op routine _ form live site fetched rest ih =>
    exact ih.trans (platform_of_fields (instruction_frame before op (loaded_instruction (base := base) site)))

theorem field_platform (j : Fin 8) (s : State) : FinishPlatform s (fieldRun (fieldKind j) s) := by
  have ok : (fieldCode (fieldKind j)).all (preservesRegisters keepsPlatformRegister) = true := by
    rcases field_kind j with add|mul
    · rw [add]; decide +kernel
    · rw [mul]; decide +kernel
  have f := decoded_register_frame keepsPlatformRegister _ s ok
  exact platform_of_fields ⟨f.regs 18 (by decide),f.vectors,f.fpsr,f.threadPointer⟩

theorem product_platform {base s t events}
    (p : LinkedExecution (PointMul.ARM64.imageAt base) s events t) : FinishPlatform s t :=
  platform_of_fields (PointMul.ARM64.platform_frame p)

theorem inverse_platform {base s t events}
    (p : LinkedExecution (PointAffine.ARM64.imageAt base) s events t) : FinishPlatform s t :=
  platform_of_fields (PointAffine.ARM64.platform_frame p)

def SystemFrame (_base : BitVec 64) (s t : State) : Prop := FinishPlatform s t

section
variable {base s t u ev}

theorem SystemFrame.empty : SystemFrame base s s := FinishPlatform.refl _

theorem SystemFrame.join (a : SystemFrame base s u) (b : SystemFrame base u t) :
    SystemFrame base s t := FinishPlatform.trans b a

theorem SystemFrame.parent (p : Crypto.ARM64.Linked.LinkedExecution (program base) s ev t) :
    SystemFrame base s t := caller_platform p

theorem SystemFrame.product
    (p : Crypto.ARM64.Linked.LinkedExecution (PointMul.ARM64.imageAt (base + destination .multiply)) s ev t) :
    SystemFrame base s t := product_platform p

theorem SystemFrame.inverse
    (p : Crypto.ARM64.Linked.LinkedExecution (PointAffine.ARM64.imageAt (base + destination .affine)) s ev t) :
    SystemFrame base s t := inverse_platform p

theorem SystemFrame.field {j v b} (_p : LeafPath base j s v b) :
    SystemFrame base (scalarEntry j s) (leafOut j s) := field_platform j _

theorem SystemFrame.lift (p : LinkedExecution (LiftX.ARM64.imageAt (liftBase base)) s ev t) :
    SystemFrame base s t := platform_of_fields (LiftX.ARM64.platform_frame p)

theorem SystemFrame.combine
    (p : LinkedExecution (PointAdd.ARM64.imageAt (PointMul.ARM64.addBase (base + destination .multiply))) s ev t) :
    SystemFrame base s t := platform_of_fields (PointAdd.ARM64.platform_frame p)

end

end Crypto.Secp256k1.Verify.ARM64
