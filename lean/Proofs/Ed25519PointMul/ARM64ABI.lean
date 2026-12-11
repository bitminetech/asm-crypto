import Proofs.Ed25519PointMul.ARM64Result
import Proofs.Ed25519PointEncode.ARM64Platform
import Proofs.Ed25519PointEncode.ARM64FPCRCode

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (preservesRegisters instruction_register_frame)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open Crypto.Ed25519.PointEncode.ARM64 (platformCompose)
open Crypto.ChaCha20.ARM64 (execute)

def retain18 (i : Nat) := i == 18

def platformSpecial (op : Instr) : Bool :=
  match op with
  | .bl .. | .tbz .. => true
  | .dataProc2 .W64 .LSRV out .. => out != .gpr 18#5
  | _ => false

def platformSafe (op : Instr) : Bool := preservesRegisters retain18 op || platformSpecial op

private theorem platformOp (op : Instr) (s : State) (safe : platformSafe op = true) :
    NativeABIFields s (execute op s) := by
  rw [platformSafe, Bool.or_eq_true] at safe
  rcases safe with held | other
  · have h := instruction_register_frame retain18 s op held
    exact ⟨h.regs 18#5 (by decide), h.vectors, h.fpsr, h.threadPointer⟩
  · cases op <;> simp only [platformSpecial, Bool.false_eq_true] at other
    case inr.bl => exact ⟨rfl, rfl, rfl, rfl⟩
    case inr.tbz w b r d =>
      rw [Crypto.ARM64.Linked.test_bit_step]
      split <;> exact ⟨rfl, rfl, rfl, rfl⟩
    case inr.dataProc2 w kind dest source count =>
      cases w <;> cases kind <;> simp only [platformSpecial, Bool.false_eq_true] at other
      have distinct : dest ≠ .gpr 18#5 := by
        intro h
        subst dest
        contradiction
      cases dest with
      | sp => exact ⟨rfl, rfl, rfl, rfl⟩
      | xzr => exact ⟨rfl, rfl, rfl, rfl⟩
      | gpr r =>
        refine ⟨?_, rfl, rfl, rfl⟩
        have neq : r ≠ 18#5 := fun h => distinct (congrArg Reg.gpr h)
        have different : (18#5 : BitVec 5) ≠ r := Ne.symm neq
        by_cases reserved : r = 31#5 <;>
          simp (config := {decide := true}) [execute, execInstWithSvc, execDataProc2,
            Crypto.Poly1305.ARM64.platformRegister, State.readReg64, State.writeReg64, State.readReg,
            State.writeReg, State.advancePC, RegFile.read, RegFile.write, different, reserved]

def programPlatformSafe (program : Program) : Bool :=
  (List.range program.code.length).all fun off => ((program.readWordOff off).bind Arm64.decode).all platformSafe

private theorem programPlatformUsesCode (a b : Program) (same : a.code = b.code) :
    programPlatformSafe a = programPlatformSafe b := by
  unfold programPlatformSafe Program.readWordOff
  rw [same]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem linkedPlatform (base : Word) (routine : Routine) : programPlatformSafe (image base routine) = true := by
  rw [programPlatformUsesCode (image base routine) (image 0#64 routine)
    (by cases routine with
      | parent => rfl
      | doublePoint op => cases op with | none => rfl | some op => cases op <;> rfl
      | addPoint op => cases op with | none => rfl | some op => cases op <;> rfl)]
  cases routine with
  | parent => decide +kernel
  | doublePoint op => cases op with | none => decide +kernel | some op => cases op <;> decide +kernel
  | addPoint op => cases op with | none => decide +kernel | some op => cases op <;> decide +kernel

private theorem checkedOp {program : Program} {pc : Word} {op : Instr}
    (safe : programPlatformSafe program = true) (fetch : program.fetch pc = some op) :
    platformSafe op = true := by
  unfold Program.fetch at fetch
  split at fetch
  next => contradiction
  next =>
    let off := (pc - program.base).toNat
    have range : off < program.code.length := by
      by_contra! past
      have absent : program.code.drop off = [] := List.drop_eq_nil_iff.mpr past
      unfold Program.readWordOff at fetch
      split at fetch
      · contradiction
      · change (match program.code.drop off with
          | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
          | _ => none).bind Arm64.decode = some op at fetch
        rw [absent] at fetch
        contradiction
    have each := List.all_eq_true.mp safe off (List.mem_range.mpr range)
    change ((program.readWordOff off).bind Arm64.decode).all platformSafe = true at each
    rw [fetch] at each
    exact each

theorem abiFrame {base : Word} {s out : State} {events}
    (run : LinkedExecution (image base) s events out) : NativeABIFields s out := by
  induction run with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | @step before endpoint instr routine rest admissible live site fetched next ih =>
    exact platformCompose (platformOp instr before (checkedOp (linkedPlatform base routine) site)) ih

theorem modeledABI {base : Word} {c : Invocation base} {out : State} {events}
    (run : LinkedExecution (image base) c.cpu events out) (result : ReturnResult c.cpu out) :
    ModeledCPUABI c.cpu out := by
  have fields := abiFrame run
  refine ⟨?_, result.stack, fields.vectors, fields.fpsr, fields.tls⟩
  funext i
  fin_cases i
  · exact fields.platform
  all_goals first | exact result.saved ⟨0, by decide⟩ | exact result.saved ⟨1, by decide⟩ |
    exact result.saved ⟨2, by decide⟩ | exact result.saved ⟨3, by decide⟩ |
    exact result.saved ⟨4, by decide⟩ | exact result.saved ⟨5, by decide⟩ |
    exact result.saved ⟨6, by decide⟩ | exact result.saved ⟨7, by decide⟩ |
    exact result.saved ⟨8, by decide⟩ | exact result.saved ⟨9, by decide⟩ |
    exact result.saved ⟨10, by decide⟩ | exact result.saved ⟨11, by decide⟩

end Crypto.Ed25519.PointMul.ARM64
