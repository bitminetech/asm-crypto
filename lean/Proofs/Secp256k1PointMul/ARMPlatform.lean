import Proofs.Secp256k1PointMul.ARMResult
import Proofs.Secp256k1PointAdd.ARMPlatform
import Proofs.Secp256k1PointDouble.ARMPlatform
import Proofs.Poly1305.ARM64LinkedABI

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (ModeledCPUABI)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters decoded_register_frame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (NativeABIFields modeled_abi_from_saved call_state platformRegister)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private def keepsPlatformRegister (r : Nat) : Bool := r == 18
private def directCall : Instr → Bool
  | .bl _ => true
  | _ => false

private def powerControl : Instr → Bool
  | .tbz .. => true
  | .dataProc2 .W64 .LSRV dst .. => decide (dst = .x10)
  | _ => false

private def preservesPlatform (op : Instr) : Bool :=
  preservesRegisters keepsPlatformRegister op || directCall op || powerControl op

private theorem all_instructions :
    ∀ n : Fin ((mulImage 0#64).code.length / 4),
    ((((mulImage 0#64).readWordOff (4 * n.val)).bind Arm64.decode).map preservesPlatform).getD false = true := by
  decide +kernel

private theorem loaded_instruction {base : BitVec 64} {pc : BitVec 64} {op : Instr}
    (site : (mulImage base).fetch pc = some op) : preservesPlatform op = true := by
  let image := mulImage base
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
    have width : image.code = (mulImage 0#64).code := rfl
    have bound : off / 4 < (mulImage 0#64).code.length / 4 := by rw [← width]; omega
    have position : 4 * (off / 4) = off := by omega
    have checked := all_instructions ⟨off / 4, bound⟩
    change ((((mulImage 0#64).readWordOff (4 * (off / 4))).bind Arm64.decode).map preservesPlatform).getD false = true at checked
    rw [position] at checked
    have wordSame : (mulImage 0#64).readWordOff off = image.readWordOff off := by
      unfold Arm64.Program.readWordOff
      rw [width]
    rw [wordSame, site] at checked
    exact checked

private theorem instruction_frame (s : State) (op : Instr) (allowed : preservesPlatform op = true) :
    NativeABIFields s (execute op s) := by
  simp only [preservesPlatform, Bool.or_eq_true] at allowed
  rcases allowed with (normal | call) | control
  · have frame : RegisterFrame keepsPlatformRegister s (execute op s) :=
      decoded_register_frame keepsPlatformRegister [op] s (by simp only [List.all_cons, List.all_nil, normal, Bool.and_self])
    exact ⟨frame.regs 18 (by decide), frame.vectors, frame.fpsr, frame.threadPointer⟩
  · unfold directCall at call
    split at call
    · rw [call_state]
      refine ⟨?_, rfl, rfl, rfl⟩
      simp [platformRegister, Arm64.Reg.lr, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]
    · contradiction
  · unfold powerControl at control
    split at control <;> try contradiction
    · rw [Crypto.ARM64.Linked.test_bit_step]
      split <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · have destination := of_decide_eq_true control
      subst_vars
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem platform_frame {base : BitVec 64} {s t : State} {events}
    (run : LinkedExecution (imageAt base) s events t) : NativeABIFields s t := by
  induction run with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | @step before _ op routine _ form live site fetched rest ih =>
    have instruction : NativeABIFields before (execute op before) := by
      cases routine with
      | main => exact instruction_frame before op (loaded_instruction site)
      | add child =>
        exact PointAdd.ARM64.platform_frame
          (.step (routine := child) form live site fetched (.nil _ rest.first_running))
      | double child =>
        exact PointDouble.ARM64.platform_frame
          (.step (routine := child) form live site fetched (.nil _ rest.first_running))
    exact ⟨ih.platform.trans instruction.platform, ih.vectors.trans instruction.vectors,
      ih.fpsr.trans instruction.fpsr, ih.tls.trans instruction.tls⟩

theorem call_abi {base : BitVec 64} {s out : State} {events} {scalar point}
    (run : LinkedExecution (imageAt base) s events out) (returned : Result s out scalar point) : ModeledCPUABI s out :=
  modeled_abi_from_saved (platform_frame run) returned.stack returned.saved

end Crypto.Secp256k1.PointMul.ARM64
