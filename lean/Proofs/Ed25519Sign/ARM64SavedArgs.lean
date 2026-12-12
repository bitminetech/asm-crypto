import Proofs.Ed25519Sign.ARM64Expand
import Proofs.ARM64.ImportedABI
import Proofs.Ed25519PointEncode.ARM64Platform

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256.ARM64 (savedRegister)

structure SavedArgs (s : State) (message signature modulus : Word) : Prop where
  message : s.readReg64 .x19 = message
  signature : s.readReg64 .x20 = signature
  modulus : s.readReg64 .x21 = modulus

theorem sampledArgs (stage : Stage) (s : State) :
    let t := childEntry stage s
    (t.readReg64 .x19, t.readReg64 .x20, t.readReg64 .x21) =
      match stage with
      | .expand => (s.readReg64 .x1, s.readReg64 .x2, s.pc + 5880#64)
      | _ => (s.readReg64 .x19, s.readReg64 .x20, s.readReg64 .x21) := by
  have h := stage_saved_arguments stage s
  let ready := runDecoded (stageSetup stage) s
  have held19 : (childEntry stage s).readReg64 .x19 = ready.readReg64 .x19 := by
    change (Crypto.Ed25519.PublicKey.ARM64.linkedBranch ready (callDelta stage)).readReg64 .x19 = _
    rfl
  have held20 : (childEntry stage s).readReg64 .x20 = ready.readReg64 .x20 := by
    change (Crypto.Ed25519.PublicKey.ARM64.linkedBranch ready (callDelta stage)).readReg64 .x20 = _
    rfl
  have held21 : (childEntry stage s).readReg64 .x21 = ready.readReg64 .x21 := by
    change (Crypto.Ed25519.PublicKey.ARM64.linkedBranch ready (callDelta stage)).readReg64 .x21 = _
    rfl
  change ((childEntry stage s).readReg64 .x19, (childEntry stage s).readReg64 .x20,
    (childEntry stage s).readReg64 .x21) = _
  rw [held19, held20, held21]
  exact h

theorem SavedArgs.from_expand {s entry out : State} {base : Word}
    (pc : s.pc = base + 32#64) (view : CPUProjection entry = CPUProjection (childEntry .expand s))
    (saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = entry.readReg64 (savedRegister i.val)) :
    SavedArgs out (s.readReg64 .x1) (s.readReg64 .x2) (base + 5912#64) := by
  have shape := sampledArgs .expand s
  have reg (r : Reg) : entry.readReg64 r = (childEntry .expand s).readReg64 r := by
    rw [← projection_read64 entry, view, projection_read64]
  refine ⟨(saved 2).trans ((reg .x19).trans (congrArg Prod.fst shape)),
    (saved 3).trans ((reg .x20).trans (congrArg (fun p => p.2.1) shape)),
    (saved 4).trans ((reg .x21).trans ((congrArg (fun p => p.2.2) shape).trans ?_))⟩
  rw [pc, BitVec.add_assoc]
  rfl

attribute [local irreducible] childEntry

private theorem laterArgs (stage : Stage) (s : State) :
    stage ≠ .expand → (match stage with
      | .expand => (s.readReg64 .x1, s.readReg64 .x2, s.pc + 5880#64)
      | _ => (s.readReg64 .x19, s.readReg64 .x20, s.readReg64 .x21)) =
      (s.readReg64 .x19, s.readReg64 .x20, s.readReg64 .x21) := by
  cases stage
  case expand => exact fun h => (h rfl).elim
  all_goals exact fun _ => rfl

theorem SavedArgs.from_sample {stage : Stage} {s out : State} {message signature modulus : Word}
    (later : stage ≠ .expand) (prior : SavedArgs s message signature modulus)
    (saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) =
      (childEntry stage s).readReg64 (savedRegister i.val)) :
    SavedArgs out message signature modulus := by
  have shape := (sampledArgs stage s).trans (laterArgs stage s later)
  exact ⟨(saved 2).trans ((congrArg Prod.fst shape).trans prior.message),
    (saved 3).trans ((congrArg (fun p => p.2.1) shape).trans prior.signature),
    (saved 4).trans ((congrArg (fun p => p.2.2) shape).trans prior.modulus)⟩

set_option maxHeartbeats 1200000 in
theorem SavedArgs.through {stage : Stage} {s entry out : State} {message signature modulus : Word}
    (later : stage ≠ .expand) (prior : SavedArgs s message signature modulus)
    (view : CPUProjection entry = CPUProjection (childEntry stage s))
    (abi : ModeledCPUABI entry out) : SavedArgs out message signature modulus := by
  have shape := sampledArgs stage s
  have h := laterArgs stage s later
  have x19 : out.readReg64 .x19 = entry.readReg64 .x19 :=
    abi.x18_to_x30 ⟨19, by decide⟩ (by decide)
  have x20 : out.readReg64 .x20 = entry.readReg64 .x20 :=
    abi.x18_to_x30 ⟨20, by decide⟩ (by decide)
  have x21 : out.readReg64 .x21 = entry.readReg64 .x21 :=
    abi.x18_to_x30 ⟨21, by decide⟩ (by decide)
  have shape := shape.trans h
  have reg (r : Reg) : entry.readReg64 r = (childEntry stage s).readReg64 r := by
    rw [← projection_read64 entry, view, projection_read64]
  exact ⟨x19.trans
      ((reg .x19).trans ((congrArg Prod.fst shape).trans prior.message)),
    x20.trans
      ((reg .x20).trans ((congrArg (fun p => p.2.1) shape).trans prior.signature)),
    x21.trans
      ((reg .x21).trans ((congrArg (fun p => p.2.2) shape).trans prior.modulus))⟩

open Crypto.Poly1305.ARM64 (NativeABIFields keepsPlatform)
open Crypto.Ed25519.PointEncode.ARM64 (platformCompose platformFromABI)

private def dispatchPlatformInstruction (i : Instr) : Bool :=
  keepsPlatform i || decide (i = .nop)

open private keep_instruction from Proofs.Poly1305.ARM64LinkedABI in
private theorem decodedPlatform (code : List Instr) (s : State) (allowed : code.all dispatchPlatformInstruction = true) :
    NativeABIFields s (runDecoded code s) := by
  induction code generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons i rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at allowed
    have single : NativeABIFields s (runDecoded [i] s) := by
      have localCheck := allowed.1
      rw [dispatchPlatformInstruction, Bool.or_eq_true] at localCheck
      rcases localCheck with operand | nop
      · exact keep_instruction s i operand
      · have equal : i = .nop := of_decide_eq_true nop
        subst i
        exact ⟨rfl, rfl, rfl, rfl⟩
    exact platformCompose single (ih _ allowed.2)

set_option maxHeartbeats 1500000 in
theorem dispatchPlatform (stage : Stage) (s : State) : NativeABIFields s (childEntry stage s) := by
  let ready := runDecoded (stageSetup stage) s
  have first : NativeABIFields s ready :=
    decodedPlatform (stageSetup stage) s (by cases stage <;> decide +kernel)
  have branch : NativeABIFields ready (Crypto.Ed25519.PublicKey.ARM64.linkedBranch ready (callDelta stage)) :=
    ⟨rfl, rfl, rfl, rfl⟩
  unfold childEntry
  exact platformCompose first branch

theorem platformThrough {stage : Stage} {s entry out : State}
    (view : CPUProjection entry = CPUProjection (childEntry stage s)) (abi : ModeledCPUABI entry out) :
    NativeABIFields s out := by
  have reg : entry.readReg64 .x18 = (childEntry stage s).readReg64 .x18 := by
    rw [← projection_read64 entry, view, projection_read64]
  have vec := congrArg State.vregs view
  have fpsr := congrArg State.fpsr view
  have tls := congrArg State.tpidrEl0 view
  have fields : NativeABIFields (childEntry stage s) entry := ⟨reg, vec, fpsr, tls⟩
  exact platformCompose (platformCompose (dispatchPlatform stage s) fields) (platformFromABI abi)

#print axioms SavedArgs.from_expand
#print axioms SavedArgs.through

end Crypto.Ed25519.Sign.ARM64
