import Proofs.BlsFp2Inverse.X86InverseCall
import Proofs.BlsFpMul.X86Replay
import Proofs.BlsFpNeg.X86ReplayCore
import Proofs.ModularAdd.X86Replay

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event platformState ScalarLeaf scalar_platform_frame)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

def decoder : Image → Array UInt8 → Option Instr
  | .wrapper => Crypto.Poly1305.X86_64.decodeChunk
  | .multiply => Crypto.Kzg.FrMul.X86_64.decodeChunk
  | .add => Crypto.P256.ModAdd.X86_64.decodeChunk
  | .inverse => Crypto.BlsFpSqrt.X86_64.decodeChunk
  | .power => Crypto.BlsFpPow.X86_64.decodeChunk
  | .negate => Crypto.BlsFpNeg.X86_64.decodeChunk

def observes : Image → Cpu → Instr → Option (List DataAccess)
  | .wrapper | .inverse | .power => Crypto.Poly1305.X86_64.localAccesses
  | .multiply => Crypto.Kzg.FrMul.X86_64.dataAccesses
  | .add => Crypto.P256.ModAdd.X86_64.dataAccesses
  | .negate => Crypto.BlsFpNeg.X86_64.localAccesses

inductive Form : Image → Instr → Prop where
  | wrapper {i : Instr} : Crypto.X25519.Invert.X86_64.LinkedForm i → Form .wrapper i
  | multiply {i : Instr} : Crypto.Kzg.FrMul.X86_64.LocalForm i → Form .multiply i
  | add {i : Instr} : Crypto.P256.ModAdd.X86_64.LocalForm i → Form .add i
  | inverse {i : Instr} : Crypto.BlsFpInverse.X86_64.WrapperForm i → Form .inverse i
  | power {i : Instr} : Crypto.BlsFpPow.X86_64.WrapperForm i → Form .power i
  | negate {i : Instr} : Crypto.BlsFpNeg.X86_64.LocalForm i → Form .negate i

private theorem add_overlay (s : Cpu) (m : Mem) (i : Instr) :
    Crypto.P256.ModAdd.X86_64.dataAccesses {s with mem := m} i =
    Crypto.P256.ModAdd.X86_64.dataAccesses s i := by
  unfold Crypto.P256.ModAdd.X86_64.dataAccesses
  split <;> first | rfl | exact Crypto.X86_64.dataAccesses_replace i s m

private theorem add_platform {i : Instr} (form : Crypto.P256.ModAdd.X86_64.LocalForm i) (s : Cpu)
    (live : s.ms = none) : platformState (step i s) = platformState s := by
  cases form
  case scalar attached => exact scalar_platform_frame i s attached
  all_goals
    subst i
    simp_all [step, Cpu.stopped, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, platformState]

private theorem power_platform {i : Instr} (form : Crypto.BlsFpPow.X86_64.WrapperForm i) (s : Cpu)
    (live : s.ms = none) : platformState (step i s) = platformState s := by
  cases form with
  | ordinary normal => exact Crypto.X25519.Invert.X86_64.linked_platform normal s live
  | scale exactOp =>
    subst i
    have direction (x y : Val) (count : Nat) (cf overflow af : Bool) (f : Flags) :
        (Flags.shiftFlags .shl .q x y count cf overflow af f).df = f.df := rfl
    simp (config := {decide := true}) [platformState, Crypto.BlsFpPow.X86_64.scaleIndex,
      X86.step, Cpu.stopped, live, Op.lockIllegal, Flags.shiftCount, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.trunc_q, Value.writeView_q, direction]

def family (base : Val) : Family Image where
  bytes := codeBytes
  address := codeBase base
  decoder := decoder
  form := Form
  observes := observes
  observes_overlay r s m i := by
    cases r
    · exact Crypto.Poly1305.X86_64.localAccesses_overlay s m i
    · exact Crypto.Kzg.FrMul.X86_64.local_accesses_overlay s m i
    · exact add_overlay s m i
    · exact Crypto.Poly1305.X86_64.localAccesses_overlay s m i
    · exact Crypto.Poly1305.X86_64.localAccesses_overlay s m i
    · exact Crypto.BlsFpNeg.X86_64.localAccesses_overlay s m i
  memory_effect := by
    intro image i form s m data live seen reads
    cases form with
    | wrapper form => exact form.memory_effect s m data live seen reads
    | multiply form => exact Crypto.Kzg.FrMul.X86_64.memory_effect i s m data form live seen reads
    | add form => exact Crypto.P256.ModAdd.X86_64.local_memory_effect s m i data form live seen reads
    | inverse form => exact form.memory_effect s m data live seen reads
    | power form => exact form.memory_effect s m data live seen reads
    | negate form => exact Crypto.BlsFpNeg.X86_64.local_memory_effect i s m data form live seen reads
  platform := by
    intro image i form s live
    cases form with
    | wrapper form => exact Crypto.X25519.Invert.X86_64.linked_platform form s live
    | multiply form => exact form.platform live
    | add form => exact add_platform form s live
    | inverse form =>
      cases form with
      | ordinary normal => exact Crypto.X25519.Invert.X86_64.linked_platform normal s live
    | power form => exact power_platform form s live
    | negate form => exact form.platform s live

theorem lift_multiply {base : Val} {authority : Authority} {s out : Cpu} {code : List Instr} {events : List Event}
    (path : Crypto.BlsFpMul.X86_64.Replay (codeBase base .multiply) authority s code events out) :
    LinkedReplay (family base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetch form seen grants rest ih =>
    exact .step (family := family base) (r := .multiply) live fetch (.multiply form) seen grants ih

theorem lift_add {base : Val} {authority : Authority} {s out : Cpu} {code : List Instr} {events : List Event}
    (path : Crypto.P256.ModAdd.X86_64.Replay (codeBytes .add) (codeBase base .add) authority s code events out) :
    LinkedReplay (family base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetch form seen grants rest ih =>
    exact .step (family := family base) (r := .add) live fetch (.add form) seen grants ih

theorem lift_negate {base : Val} {authority : Authority} {s out : Cpu} {code : List Instr} {events : List Event}
    (path : Crypto.BlsFpNeg.X86_64.Replay (codeBytes .negate) (codeBase base .negate) authority s code events out) :
    LinkedReplay (family base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetch form seen grants rest ih =>
    exact .step (family := family base) (r := .negate) live fetch (.negate form) seen grants ih

theorem inverse_wrapper {base : Val} {authority : Authority} {s out : Cpu} {events : List Event}
    (path : Crypto.BlsFpInverse.X86_64.WrapperReplay (inverseAt base) authority s events out) :
    LinkedReplay (family base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetch form seen grants rest ih =>
    exact .step (family := family base) (r := .inverse) live fetch (.inverse form) seen grants ih

theorem inverse_power_wrapper {base : Val} {authority : Authority} {s out : Cpu} {events : List Event}
    (path : Crypto.BlsFpPow.X86_64.WrapperReplay (codeBase base .power) authority s events out) :
    LinkedReplay (family base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetch form seen grants rest ih =>
    exact .step (family := family base) (r := .power) live fetch (.power form) seen grants ih

theorem inverse_power {base : Val} {authority : Authority} {s out : Cpu} {events : List Event}
    (path : Crypto.BlsFpPow.X86_64.Native (codeBase base .power) authority s events out) :
    LinkedReplay (family base) authority s events out := by
  induction path with
  | done => exact .nil _
  | wrapper first _ ih => exact (inverse_power_wrapper first).append ih
  | product first _ ih =>
    have delta : Crypto.BlsFpPow.X86_64.calleeBase (codeBase base .power) = codeBase base .multiply :=
      nested_product_address base
    rw [delta] at first
    exact (lift_multiply first).append ih

theorem lift_authority {base : Val} {authority : Authority} {scope : BorrowScope}
    {s out : Cpu} {events : List Event}
    (path : LinkedReplay (family base) (Crypto.BlsFp2SignBit.X86_64.childAuthority authority scope) s events out) :
    LinkedReplay (family base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | @step s t image instr events data live fetch form seen grants rest ih =>
    refine .step (family := family base) (r := image) live fetch form seen ?_ ih
    refine ⟨fun p h => ⟨(grants.1 p h).1, (grants.1 p h).2.1⟩, ?_⟩
    intro action found p bytes
    obtain ⟨canon, permit⟩ := grants.2 action found p bytes
    refine ⟨canon, ?_⟩
    cases writing : action.write <;> simp only [writing, Bool.false_eq_true, if_false, if_true] at permit ⊢
    all_goals exact permit.1

theorem lift_inverse {base : Val} {c : InverseInvocation (inverseAt base)} {s out : Cpu}
    {events : List Event} (path : InverseNative c s events out) :
    LinkedReplay (family base) c.authority s events out := by
  induction path with
  | done => exact .nil _
  | wrapper first _ ih => exact (inverse_wrapper first).append ih
  | power first _ ih => exact (lift_authority (inverse_power first)).append ih

end Crypto.BlsFp2Inverse.X86_64
