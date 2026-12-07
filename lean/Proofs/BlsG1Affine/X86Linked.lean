import Proofs.BlsG1Affine.X86Fragments
import Proofs.BlsG1Affine.Layout
import Proofs.BlsFp6Mul.X86Linked
import Proofs.BlsFp2Inverse.X86Linked

namespace Crypto.BlsG1Affine.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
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

def fieldAnchor (s : Cpu) : Val := inverseBase s - BitVec.ofInt 64 Crypto.BlsFp2Inverse.x86InverseDelta

theorem field_inverse (s : Cpu) : Crypto.BlsFp2Inverse.X86_64.inverseAt (fieldAnchor s) = inverseBase s :=
  BitVec.sub_add_cancel _ _

inductive FieldImage where
  | inverse | power | multiply

def FieldImage.original : FieldImage → Crypto.BlsFp2Inverse.X86_64.Image
  | .inverse => .inverse
  | .power => .power
  | .multiply => .multiply

def fieldFamily (s : Cpu) : Family FieldImage :=
  let parent := Crypto.BlsFp2Inverse.X86_64.family (fieldAnchor s)
  {
    bytes := fun i => parent.bytes i.original
    address := fun i => parent.address i.original
    decoder := fun i => parent.decoder i.original
    form := fun i => parent.form i.original
    observes := fun i => parent.observes i.original
    observes_overlay := fun i => parent.observes_overlay i.original
    memory_effect := fun {r i} => parent.memory_effect (r := r.original) (i := i)
    platform := fun {r i} => parent.platform (r := r.original) (i := i)
  }

theorem field_multiply (s : Cpu) :
    (fieldFamily s).address .multiply = s.rip + BitVec.ofInt 64 x86MultiplyDelta := by
  change (inverseBase s - BitVec.ofInt 64 Crypto.BlsFp2Inverse.x86InverseDelta) +
    BitVec.ofInt 64 Crypto.BlsFp2Inverse.x86MulDelta = _
  have delta : BitVec.ofInt 64 x86InverseDelta - BitVec.ofInt 64 Crypto.BlsFp2Inverse.x86InverseDelta +
      BitVec.ofInt 64 Crypto.BlsFp2Inverse.x86MulDelta = BitVec.ofInt 64 x86MultiplyDelta := by decide +kernel
  unfold inverseBase
  bv_omega

inductive Image where
  | wrapper
  | field (image : FieldImage)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .field r => Crypto.BlsFp2Inverse.X86_64.codeBytes r.original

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
