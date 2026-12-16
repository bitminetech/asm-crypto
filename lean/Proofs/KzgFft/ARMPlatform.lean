import Proofs.KzgFft.ARMLocal
import Proofs.BlsG1Uncompress.ARMPlatformScan
import Proofs.BlsG1Double.ARMPlatform
import Proofs.BlsG1Compress.ARMPlatform
import Proofs.BlsG1Mul.ARMStandardDoubleView

set_option maxRecDepth 22000
set_option maxHeartbeats 21000000

namespace Crypto.Kzg.Fft.ARM64

open Arm64
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.BlsG1Uncompress.ARM64 (keepsPlatform frame_checked)
open Crypto.Poly1305.ARM64 (decodeAt routineImage)
open Crypto.Kzg.Fft.Image (arm64Instructions)
open Crypto.BlsG1Double.ARM64 (protectedRegister)

private def checked (i : Instr) := keepsPlatform i || decide (i = .dataProc2 .W64 .LSRV .x9 .x25 .x23 ∨
  i = .dataProc2 .W64 .LSLV .x10 .x10 .x23 ∨
  i = .dataProc2 .W64 .LSLV .x9 .x9 .x11 ∨
  i = .dataProc2 .W64 .LSLV .x11 .x11 .x23 ∨
  i = .dataProc2 .W64 .LSLV .x10 .x10 .x9 ∨
  i = .dataProc2 .W64 .LSRV .x11 .x11 .x9)

private theorem framed (s : State) (i : Instr) (h : checked i = true) :
    RegisterFrame protectedRegister s (execute i s) := by
  rcases Bool.or_eq_true_iff.mp h with a|a
  · exact frame_checked _ _ a
  rcases of_decide_eq_true a with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    refine ⟨?_,rfl,rfl,rfl⟩
    intro r keep
    have e : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp keep)
    rw [e]
    rfl

private theorem fetch_extent (program : Program) (pc : Address) (op : Instr)
    (fetched : program.fetch pc = some op) :
    let off := (pc - program.base).toNat
    off % 4 = 0 ∧ off < program.code.length := by
  unfold Program.fetch Program.readWordOff at fetched
  split at fetched
  · cases fetched
  · split at fetched
    · cases fetched
    · rename_i multiple
      dsimp only
      refine ⟨Classical.not_not.mp multiple, ?_⟩
      by_contra! past
      have empty := List.drop_eq_nil_iff.mpr past
      simp only [empty, Option.bind_none] at fetched
      cases fetched

private theorem image_fetch (bytes : List (Array UInt8)) (base pc : Address) :
    (routineImage bytes base).fetch pc = Crypto.Poly1305.ARM64.decodeAt (routineImage bytes) (pc - base).toNat := rfl

private theorem fetched_checked (bytes : List (Array UInt8)) (base pc : Address) (op : Instr) (count : Nat)
    (size : (routineImage bytes 0#64).code.length = 4 * count)
    (certificate : ∀ j : Fin count,
      ((Crypto.Poly1305.ARM64.decodeAt (routineImage bytes) (4 * j.val)).map checked).getD true = true)
    (fetched : (routineImage bytes base).fetch pc = some op) : checked op = true := by
  have ⟨aligned, fits⟩ := fetch_extent (routineImage bytes base) pc op fetched
  change (pc - base).toNat % 4 = 0 at aligned
  change (pc - base).toNat < (routineImage bytes 0#64).code.length at fits
  rw [size] at fits
  let j : Fin count := ⟨(pc - base).toNat / 4, by omega⟩
  have byteOffset : 4 * j.val = (pc - base).toNat := by change 4 * ((pc - base).toNat / 4) = _; omega
  have checked := certificate j
  have atSite := (image_fetch bytes base pc).symm.trans fetched
  simpa only [byteOffset, atSite, Option.map_some, Option.getD_some] using checked

private theorem main_platform :
    (routineImage Image.arm64Instructions 0#64).code.length = 4 * 92 ∧
    ∀ i : Fin 92, ((Crypto.Poly1305.ARM64.decodeAt (routineImage Image.arm64Instructions) (4 * i.val)).map checked).getD true = true := by
  constructor <;> decide +kernel

private theorem reversal_platform :
    (routineImage Crypto.KzgBitReversal.arm64Instructions 0#64).code.length = 4 * 26 ∧
    ∀ i : Fin 26, ((Crypto.Poly1305.ARM64.decodeAt (routineImage Crypto.KzgBitReversal.arm64Instructions) (4 * i.val)).map checked).getD true = true := by
  constructor <;> decide +kernel

private theorem mul_platform :
    (routineImage FrMul.arm64Instructions 0#64).code.length = 4 * 219 ∧
    ∀ i : Fin 219, ((Crypto.Poly1305.ARM64.decodeAt (routineImage FrMul.arm64Instructions) (4 * i.val)).map checked).getD true = true := by
  constructor <;> decide +kernel

private theorem add_platform :
    (routineImage FrAdd.arm64Instructions 0#64).code.length = 4 * 24 ∧
    ∀ i : Fin 24, ((Crypto.Poly1305.ARM64.decodeAt (routineImage FrAdd.arm64Instructions) (4 * i.val)).map checked).getD true = true := by
  constructor <;> decide +kernel

private theorem sub_platform :
    (routineImage FrSub.arm64Instructions 0#64).code.length = 4 * 24 ∧
    ∀ i : Fin 24, ((Crypto.Poly1305.ARM64.decodeAt (routineImage FrSub.arm64Instructions) (4 * i.val)).map checked).getD true = true := by
  constructor <;> decide +kernel

theorem path_platform {base : Address} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events t) : RegisterFrame protectedRegister s t := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | @step s _ op image _ allowed live atPC fetched tail ih =>
    apply RegisterFrame.trans _ ih
    cases image with
    | main => exact framed s op (fetched_checked Image.arm64Instructions base s.pc op 92
        main_platform.1 main_platform.2 atPC)
    | reversal => exact framed s op (fetched_checked Crypto.KzgBitReversal.arm64Instructions (reversalBase base) s.pc op 26
        reversal_platform.1 reversal_platform.2 atPC)
    | mul => exact framed s op (fetched_checked FrMul.arm64Instructions (mulBase base) s.pc op 219
        mul_platform.1 mul_platform.2 atPC)
    | add => exact framed s op (fetched_checked FrAdd.arm64Instructions (addBase base) s.pc op 24
        add_platform.1 add_platform.2 atPC)
    | sub => exact framed s op (fetched_checked FrSub.arm64Instructions (subBase base) s.pc op 24
        sub_platform.1 sub_platform.2 atPC)

#print axioms path_platform

end Crypto.Kzg.Fft.ARM64
