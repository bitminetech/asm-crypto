import Proofs.Ed25519FePow.ARM64FreshExit
import Proofs.ARM64.ImportedABI

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters instruction_register_frame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Poly1305.ARM64 (decodeAt routineImage call_state)
open Crypto.X25519.Invert.ARM64 (variableShift)

private def testBit : Instr := skipProduct
private def joinBranch : Instr := .b 20#64

def keepPlatformRegister (i : Nat) : Bool := i == 18

private def plainCall : Instr → Bool
  | .bl _ => true
  | _ => false

def keepsPlatform (op : Instr) : Bool :=
  preservesRegisters keepPlatformRegister op || (plainCall op || decide (op = variableShift ∨ op = testBit ∨ op = joinBranch))

private theorem platform_register (r : BitVec 5) (chosen : keepPlatformRegister r.toNat = true) : r = 18#5 :=
  BitVec.eq_of_toNat_eq (beq_iff_eq.mp chosen)

private theorem call_frame (s : State) (delta : Word) :
    RegisterFrame keepPlatformRegister s (execute (.bl delta) s) := by
  rw [call_state]
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r chosen
  rw [platform_register r chosen]
  rfl

private theorem branch_frame (s : State) (op : Instr)
    (one : op = variableShift ∨ op = testBit ∨ op = joinBranch) :
    RegisterFrame keepPlatformRegister s (execute op s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r chosen
    rw [platform_register r chosen]
    rcases one with rfl | rfl | rfl
    · rfl
    · unfold testBit
      rw [skip_effect]
      split <;> rfl
    · rfl
  all_goals
    rcases one with rfl | rfl | rfl
    · rfl
    · unfold testBit
      rw [skip_effect]
      split <;> rfl
    · rfl

private theorem frame_of_checked (s : State) (op : Instr)
    (checked : keepsPlatform op = true) : RegisterFrame keepPlatformRegister s (execute op s) := by
  rcases Bool.or_eq_true_iff.mp checked with checked | extra
  · exact instruction_register_frame _ _ _ checked
  · rcases Bool.or_eq_true_iff.mp extra with call | shift
    · cases op <;> simp only [plainCall, Bool.false_eq_true] at call
      exact call_frame _ _
    · exact branch_frame s op (of_decide_eq_true shift)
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

set_option maxRecDepth 20000 in
private theorem wrapper_size : (powerProgram 0#64).code.length = 200 := by decide +kernel

set_option maxRecDepth 40000 in
private theorem product_size : (Crypto.Ed25519.FeMul.ARM64.image 0#64).code.length = 608 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem wrapper_frames : ∀ i : Fin 50,
    ((decodeAt powerProgram (4 * i.val)).map keepsPlatform).getD true = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 18000000 in
private theorem callee_frames : ∀ i : Fin 152,
    ((decodeAt Crypto.Ed25519.FeMul.ARM64.image (4 * i.val)).map keepsPlatform).getD true = true := by decide +kernel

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

private theorem fetched_at {base : Word} {pc : Word} {op : Instr} {routine : Routine}
    (fetched : (imageAt base routine).fetch pc = some op) : keepsPlatform op = true := by
  cases routine with
  | wrapper => exact fetched_checked instructions base pc op 50 wrapper_size wrapper_frames fetched
  | multiplier =>
    exact fetched_checked Crypto.Ed25519.FeMul.ARM64.instructions (base + BitVec.ofNat 64 multiplierOffset) pc op 152
      product_size callee_frames fetched

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem path_platform {base : Word} {s t : State} {events : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) s events t) : RegisterFrame keepPlatformRegister s t := by
  induction walk with
  | nil => exact RegisterFrame.refl _ _
  | step _ _ declared _ _ later => exact (frame_of_checked _ _ (fetched_at (base := base) declared)).trans later

private theorem saved_number : ∀ i : Fin 13, i.val ≠ 0 →
    ∃ j : Fin 12, savedRegister j.val = .gpr (BitVec.ofNat 5 (18 + i.val)) := by decide +kernel

theorem serial_abi {base : Word} (c : Call base) {out : State} {events : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) c.cpu events out) (result : SerialResult c out) :
    ModeledCPUABI c.cpu out := by
  have platform := path_platform walk
  refine ⟨?_, result.sp, platform.vectors, platform.fpsr, platform.threadPointer⟩
  funext i
  by_cases x18 : i.val = 0
  · have first : i = 0 := Fin.ext x18
    subst i
    exact platform.regs 18#5 (by decide)
  · obtain ⟨j, location⟩ := saved_number i x18
    simp only [nonvolatile, ← location]
    exact result.saved j

end Crypto.Ed25519.FePow.ARM64
