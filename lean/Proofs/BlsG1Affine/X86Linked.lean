import Proofs.BlsG1Affine.X86Fragments
import Proofs.BlsG1Affine.Layout
import Proofs.BlsFp6Mul.X86Linked
import Proofs.BlsFpInverse.X86StandardAmbient
import Proofs.X86_64.LinkedExecution

namespace Crypto.BlsG1Affine.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.FieldReplay (Replay fetch)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.Keccak256 (byteLength)

def stackBytes : Nat := 1208

def frame (s : Cpu) : Region := ⟨s.regs.get .rsp - 1208#64, stackBytes⟩

def layout (s : Cpu) : Layout :=
  ⟨s.regs.get .rdi, s.regs.get .rsp - 200#64, s.regs.get .rsi, ⟨(frame s).base, 1008⟩⟩

def inputArea (s : Cpu) : Region := (layout s).region .input
def outputArea (s : Cpu) : Region := (layout s).region .output

def read (l : Layout) (m : Mem) (op : Operand) : Nat :=
  (readLimbs m (op.address l)).value

def inverseBase (s : Cpu) : Val := s.rip + BitVec.ofInt 64 x86InverseDelta

class FeatureProfile where
  fast : Bool

variable [profile : FeatureProfile]

abbrev accelerated := profile.fast

abbrev FieldImage := Crypto.BlsFpInverse.X86_64.Standard.Image

def fieldDecoder : FieldImage → Array UInt8 → Option Instr
  | .inverse => Crypto.BlsFpInverse.X86_64.Standard.decodeChunk
  | .power => Crypto.BlsFpPow.X86_64.Standard.decodeChunk
  | .multiply => if accelerated then Crypto.BlsFpMul.X86_64.ADX.decodeChunk else Crypto.Kzg.FrMul.X86_64.decodeChunk

def fieldAccesses : FieldImage → Cpu → Instr → Option (List DataAccess)
  | .inverse => Crypto.BlsFpInverse.X86_64.Standard.accesses
  | .power => Crypto.BlsFpPow.X86_64.accesses
  | .multiply => if accelerated then Crypto.BlsFpMul.X86_64.ADX.dataAccesses else Crypto.Kzg.FrMul.X86_64.dataAccesses

def fieldForm : FieldImage → Instr → Prop
  | .inverse => Crypto.BlsFpInverse.X86_64.Standard.WrapperForm
  | .power => Crypto.BlsFpPow.X86_64.WrapperForm
  | .multiply => if accelerated then Crypto.BlsFpMul.X86_64.ADX.LocalForm else Crypto.Kzg.FrMul.X86_64.LocalForm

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

def fieldFamily (s : Cpu) : Family FieldImage where
  bytes := Crypto.BlsFpInverse.X86_64.Standard.imageInstructions accelerated
  address := Crypto.BlsFpInverse.X86_64.Standard.imageBase accelerated (inverseBase s)
  decoder := fieldDecoder
  form := fieldForm
  observes := fieldAccesses
  observes_overlay r s m i := by
    cases r
    · unfold fieldAccesses Crypto.BlsFpInverse.X86_64.Standard.accesses
      split <;> first | rfl | exact Crypto.Poly1305.X86_64.localAccesses_overlay s m i
    · unfold fieldAccesses Crypto.BlsFpPow.X86_64.accesses
      exact Crypto.Poly1305.X86_64.localAccesses_overlay s m i
    · unfold fieldAccesses
      split
      · exact Crypto.BlsFpMul.X86_64.ADX.local_accesses_overlay s m i
      · exact Crypto.Kzg.FrMul.X86_64.local_accesses_overlay s m i
  memory_effect := by
    intro image i form s m data live seen reads
    cases image
    · exact Crypto.BlsFpInverse.X86_64.Standard.WrapperForm.memory_effect form s m data live seen reads
    · exact Crypto.BlsFpPow.X86_64.WrapperForm.memory_effect form s m data live seen reads
    · simp only [fieldForm, fieldAccesses] at form seen
      split at form <;> rename_i chosen
      · simp only [chosen, if_true] at seen
        exact Crypto.BlsFpMul.X86_64.ADX.memory_effect i s m data form live seen reads
      · simp only [chosen, if_false] at seen
        exact Crypto.Kzg.FrMul.X86_64.memory_effect i s m data form live seen reads
  platform := by
    intro image i form s live
    cases image
    · change Crypto.BlsFpInverse.X86_64.Standard.WrapperForm i at form
      cases form with
      | ordinary form => exact Crypto.X25519.Invert.X86_64.linked_platform form s live
      | idle same =>
        subst i
        rw [Crypto.BlsFpInverse.X86_64.Standard.nop_effect _ live]
        rfl
    · exact power_platform form s live
    · change (if accelerated then Crypto.BlsFpMul.X86_64.ADX.LocalForm else Crypto.Kzg.FrMul.X86_64.LocalForm) i at form
      by_cases fast : accelerated = true
      · rw [if_pos fast] at form
        exact form.platform live
      · rw [if_neg fast] at form
        exact form.platform live

theorem field_multiply (s : Cpu) :
    (fieldFamily s).address .multiply = s.rip + BitVec.ofInt 64 x86MultiplyDelta := by
  change Crypto.BlsFpInverse.X86_64.Standard.multiplyAt accelerated (inverseBase s) = _
  unfold Crypto.BlsFpInverse.X86_64.Standard.multiplyAt Crypto.BlsFpPow.X86_64.Standard.calleeBase
    Crypto.BlsFpInverse.X86_64.Standard.powAt inverseBase
  simp only [BitVec.add_assoc]
  congr 1
  have delta (fast : Bool) : BitVec.ofInt 64 x86InverseDelta +
      (BitVec.ofInt 64 (Crypto.BlsFpInverse.X86_64.Standard.powDelta fast) +
        BitVec.ofInt 64 (Crypto.BlsFpPow.X86_64.Standard.mulDelta fast)) =
      BitVec.ofInt 64 x86MultiplyDelta := by cases fast <;> decide +kernel
  exact delta accelerated

inductive Image where
  | wrapper
  | field (image : FieldImage)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .field r => Crypto.BlsFpInverse.X86_64.Standard.imageInstructions accelerated r

def Image.address (s : Cpu) : Image → Val
  | .wrapper => s.rip
  | .field r => (fieldFamily s).address r

def Image.region (s : Cpu) (image : Image) : Region :=
  ⟨image.address s, byteLength image.bytes⟩

def callEvent (site : Site) (off : Nat) (s : Cpu) : Event :=
  (s.rip, call site off, [⟨true, s.regs.get .rsp - 8#64, 8⟩])

abbrev decoder := Crypto.P256.ModAdd.X86_64.decodeChunk

inductive Path (start : Cpu) (a : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Path start a s [] s
  | localSegment {curr next out : Cpu} {ops : List Instr} {head rest : List Event}
      (first : Replay decoder x86Instructions start.rip a curr ops head next)
      (last : Path start a next rest out) : Path start a curr (head ++ rest) out
  | call {curr out : Cpu} {events : List Event} (site : Site) (off : Nat)
      (live : curr.ms = none)
      (fetched : fetch decoder x86Instructions start.rip curr = some (X86_64.call site off))
      (atCall : curr.rip = start.rip + BitVec.ofNat 64 off)
      (target : canonical (callee site start.rip) = true)
      (grants : PermittedAccesses a curr (X86_64.call site off) (callEvent site off curr).2.2)
      (tail : Path start a (callState site off start.rip curr) events out) :
    Path start a curr (callEvent site off curr :: events) out
  | field {curr next out : Cpu} {head rest : List Event}
      (first : LinkedReplay (fieldFamily start) a curr head next)
      (last : Path start a next rest out) : Path start a curr (head ++ rest) out

theorem Path.append {start curr next out : Cpu} {a : Authority} {head rest : List Event}
    (left : Path start a curr head next) (right : Path start a next rest out) :
    Path start a curr (head ++ rest) out := by
  induction left with
  | nil => exact right
  | call site off live fetched pc valid grants _ ih => exact .call site off live fetched pc valid grants (ih right)
  | localSegment front _ ih => simpa only [List.append_assoc] using Path.localSegment front (ih right)
  | field front _ ih => simpa only [List.append_assoc] using Path.field front (ih right)

end Crypto.BlsG1Affine.X86_64
