import Proofs.BlsFp2Sqrt.ARMBranch
import Proofs.BlsFp2Sqrt.ARMReturn
import Proofs.BlsFpPow.ARMStandardABI

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters instruction_register_frame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Poly1305.ARM64 (decodeAt routineImage call_state)

abbrev Word := BitVec 64

def keepPlatformRegister (i : Nat) : Bool := i == 18

private def plainCall : Instr → Bool
  | .bl _ => true
  | _ => false

def keepsPlatform (op : Instr) : Bool :=
  preservesRegisters keepPlatformRegister op ||
    (plainCall op || (decide (op = BlsFpPow.ARM64.shiftWord) || decide (op = .nop)))

private theorem platform_register (r : BitVec 5) (chosen : keepPlatformRegister r.toNat = true) : r = 18#5 :=
  BitVec.eq_of_toNat_eq (beq_iff_eq.mp chosen)

private theorem call_frame (s : State) (delta : Word) :
    RegisterFrame keepPlatformRegister s (execute (.bl delta) s) := by
  rw [call_state]
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r chosen
  rw [platform_register r chosen]
  rfl

private theorem shift_frame (s : State) :
    RegisterFrame keepPlatformRegister s (execute BlsFpPow.ARM64.shiftWord s) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r chosen
  rw [platform_register r chosen]
  rfl

private theorem frame_of_checked (s : State) (op : Instr)
    (checked : keepsPlatform op = true) : RegisterFrame keepPlatformRegister s (execute op s) := by
  rcases Bool.or_eq_true_iff.mp checked with allowed | extra
  · exact instruction_register_frame _ _ _ allowed
  · rcases Bool.or_eq_true_iff.mp extra with call | rest
    · cases op <;> simp only [plainCall, Bool.false_eq_true] at call
      exact call_frame _ _
    · rcases Bool.or_eq_true_iff.mp rest with shift | nop
      · cases (of_decide_eq_true shift)
        exact shift_frame s
      · cases (of_decide_eq_true nop)
        exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

private theorem fetch_extent (program : Program) (pc : Word) (op : Instr)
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

private theorem image_fetch (bytes : List (Array UInt8)) (base pc : Word) :
    (routineImage bytes base).fetch pc = decodeAt (routineImage bytes) (pc - base).toNat := rfl

private theorem fetched_checked (bytes : List (Array UInt8)) (base pc : Word) (op : Instr) (count : Nat)
    (size : (routineImage bytes 0#64).code.length = 4 * count)
    (certificate : ∀ j : Fin count,
      ((decodeAt (routineImage bytes) (4 * j.val)).map keepsPlatform).getD true = true)
    (fetched : (routineImage bytes base).fetch pc = some op) : keepsPlatform op = true := by
  have ⟨aligned, fits⟩ := fetch_extent (routineImage bytes base) pc op fetched
  change (pc - base).toNat % 4 = 0 at aligned
  change (pc - base).toNat < (routineImage bytes 0#64).code.length at fits
  rw [size] at fits
  let j : Fin count := ⟨(pc - base).toNat / 4, by omega⟩
  have byteOffset : 4 * j.val = (pc - base).toNat := by change 4 * ((pc - base).toNat / 4) = _; omega
  have checked := certificate j
  have atSite := (image_fetch bytes base pc).symm.trans fetched
  simpa only [byteOffset, atSite, Option.map_some, Option.getD_some] using checked


set_option maxRecDepth 18000 in
private theorem wrapper_platform_certificate :
    (routineImage arm64Instructions 0#64).code.length = 4 * 127 ∧
    ∀ j : Fin 127, ((decodeAt (routineImage arm64Instructions) (4 * j.val)).map keepsPlatform).getD true = true := by
  decide +kernel

private theorem inverse_platform_certificate :
    (routineImage BlsFpInverse.Standard.arm64Instructions 0#64).code.length = 4 * 20 ∧
    ∀ j : Fin 20,
      ((decodeAt (routineImage BlsFpInverse.Standard.arm64Instructions) (4 * j.val)).map keepsPlatform).getD true = true := by
  decide +kernel

private theorem addition_platform_certificate :
    (routineImage BlsFpAdd.StandardImage.arm64Instructions 0#64).code.length = 4 * 39 ∧
    ∀ j : Fin 39,
      ((decodeAt (routineImage BlsFpAdd.StandardImage.arm64Instructions) (4 * j.val)).map keepsPlatform).getD true = true := by
  decide +kernel

private theorem nested_platform {base : Address} {s : State} {op : Instr}
    (part : BlsFpPow.ARM64.Standard.Image) (allowed : Crypto.ARM64.Linked.Operation op)
    (running : s.status = .Running) (next : (execute op s).status = .Running)
    (declared : (BlsFpPow.ARM64.Standard.imageAt (powerAt base) part).fetch s.pc = some op)
    (loaded : (BlsFpPow.ARM64.Standard.imageAt (powerAt base) part).fetchMem s.mem s.pc = some op) :
    RegisterFrame keepPlatformRegister s (execute op s) := by
  have step : LinkedExecution (BlsFpPow.ARM64.Standard.imageAt (powerAt base)) s
      [instructionObservation op s] (execute op s) :=
    .step (routine := part) allowed running declared loaded (.nil _ next)
  exact BlsFpPow.ARM64.Standard.path_platform step

theorem path_platform {base : Address} {s t : State} {events : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) s events t) : RegisterFrame keepPlatformRegister s t := by
  induction walk with
  | nil => exact RegisterFrame.refl _ _
  | @step state _ op routine trace allowed running declared loaded rest later =>
    apply RegisterFrame.trans _ later
    cases routine
    · exact frame_of_checked _ _ (fetched_checked arm64Instructions base state.pc op 127
        wrapper_platform_certificate.1 wrapper_platform_certificate.2 declared)
    · exact nested_platform .wrapper allowed running rest.first_running declared loaded
    · exact frame_of_checked _ _ (fetched_checked BlsFpInverse.Standard.arm64Instructions (inverseAt base) state.pc op 20
        inverse_platform_certificate.1 inverse_platform_certificate.2 declared)
    · apply nested_platform .product allowed running rest.first_running
      · rw [← power_image]
        exact declared
      · rw [← power_image]
        exact loaded
    · exact frame_of_checked _ _ (fetched_checked BlsFpAdd.StandardImage.arm64Instructions (addAt base) state.pc op 39
        addition_platform_certificate.1 addition_platform_certificate.2 declared)

private theorem saved_number : ∀ i : Fin 13, i.val ≠ 0 →
    ∃ j : Fin 12, savedRegister j.val = .gpr (BitVec.ofNat 5 (18 + i.val)) := by decide +kernel

theorem return_abi {base : Address} (c : Invocation base) {s : State} {events}
    (path : LinkedExecution (imageAt base) c.cpu events (completed s))
    (result : Returned c.cpu s) : ModeledCPUABI c.cpu (completed s) := by
  have platform := path_platform path
  refine ⟨?_, result.sp, platform.vectors, platform.fpsr, platform.threadPointer⟩
  funext i
  by_cases x18 : i.val = 0
  · have first : i = 0 := Fin.ext x18
    subst i
    exact platform.regs 18#5 (by decide)
  · obtain ⟨j, location⟩ := saved_number i x18
    simp only [nonvolatile, ← location]
    exact result.savedWords j

end Crypto.BlsFp2Sqrt.ARM64
