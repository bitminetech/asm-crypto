import Proofs.BlsFp6Inverse.X86Fragments
import Proofs.BlsFp6Inverse.Layout
import Proofs.BlsFp6Mul.X86Linked
import Proofs.BlsFp2Square.X86Linked
import Proofs.BlsFp2Inverse.X86Linked

namespace Crypto.BlsFp6Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (Replay fetch)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.Keccak256 (byteLength)

def stackBytes : Nat := 1704

def frame (s : Cpu) : Region := ⟨s.regs.get .rsp - 1704#64, stackBytes⟩

def layout (s : Cpu) : Layout :=
  ⟨s.regs.get .rdi, s.regs.get .rsp - 536#64, s.regs.get .rsi, ⟨(frame s).base, 1168⟩⟩

def inputArea (s : Cpu) : Region := (layout s).group .input
def outputArea (s : Cpu) : Region := (layout s).group .result

def read (l : Layout) (m : Mem) (op : Operand) : Crypto.BlsFp6Mul.Pair :=
  let p := op.address l
  ((readLimbs m p).value, (readLimbs m (p + 48#64)).value)

def anchor (s : Cpu) (delta : Int) : Cpu := {s with rip := s.rip + BitVec.ofInt 64 delta}

def inverseBase (s : Cpu) : Val := (anchor s x86InverseDelta).rip

inductive Image where
  | wrapper
  | multiply (which : Crypto.BlsFp2Mul.X86_64.Image)
  | add (which : Crypto.BlsFp2Add.X86_64.Image)
  | subtract (which : Crypto.BlsFp2Sub.X86_64.Image)
  | nonresidue (which : Crypto.BlsFp2MulNr.X86_64.Image)
  | square (which : Crypto.BlsFp2Square.X86_64.Image)
  | inverse (which : Crypto.BlsFp2Inverse.X86_64.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => x86Instructions
  | .multiply r => r.bytes
  | .add r => r.bytes
  | .subtract r => r.bytes
  | .nonresidue r => r.bytes
  | .square r => r.bytes
  | .inverse r => Crypto.BlsFp2Inverse.X86_64.codeBytes r

def Image.address (s : Cpu) : Image → Val
  | .wrapper => s.rip
  | .multiply r => r.address (anchor s x86MulDelta)
  | .add r => r.address (anchor s x86AddDelta)
  | .subtract r => r.address (anchor s x86SubDelta)
  | .nonresidue r => r.address (anchor s x86NonresidueDelta)
  | .square r => r.address (anchor s x86SquareDelta)
  | .inverse r => Crypto.BlsFp2Inverse.X86_64.codeBase (inverseBase s) r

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
  | multiply {child curr next out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start x86MulDelta).rip)
      (first : Crypto.BlsFp2Mul.X86_64.Path child a curr head next)
      (last : Path start a next rest out) : Path start a curr (head ++ rest) out
  | add {child curr next out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start x86AddDelta).rip)
      (first : Crypto.BlsFp2Add.X86_64.Path child a curr head next)
      (last : Path start a next rest out) : Path start a curr (head ++ rest) out
  | subtract {child curr next out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start x86SubDelta).rip)
      (first : Crypto.BlsFp2Sub.X86_64.Path child a curr head next)
      (last : Path start a next rest out) : Path start a curr (head ++ rest) out
  | nonresidue {child curr next out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start x86NonresidueDelta).rip)
      (first : Crypto.BlsFp2MulNr.X86_64.Path child a curr head next)
      (last : Path start a next rest out) : Path start a curr (head ++ rest) out
  | square {child curr next out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start x86SquareDelta).rip)
      (first : Crypto.BlsFp2Square.X86_64.Path child a curr head next)
      (last : Path start a next rest out) : Path start a curr (head ++ rest) out
  | inverse {curr next out : Cpu} {head rest : List Event}
      (first : LinkedReplay (Crypto.BlsFp2Inverse.X86_64.family (inverseBase start)) a curr head next)
      (last : Path start a next rest out) : Path start a curr (head ++ rest) out

theorem Path.append {start curr next out : Cpu} {a : Authority} {head rest : List Event}
    (left : Path start a curr head next) (right : Path start a next rest out) :
    Path start a curr (head ++ rest) out := by
  induction left with
  | nil => exact right
  | call site off live fetched pc valid grants _ ih => exact .call site off live fetched pc valid grants (ih right)
  | localSegment front _ ih => simpa only [List.append_assoc] using Path.localSegment front (ih right)
  | multiply pc front _ ih => simpa only [List.append_assoc] using Path.multiply pc front (ih right)
  | add pc front _ ih => simpa only [List.append_assoc] using Path.add pc front (ih right)
  | subtract pc front _ ih => simpa only [List.append_assoc] using Path.subtract pc front (ih right)
  | nonresidue pc front _ ih => simpa only [List.append_assoc] using Path.nonresidue pc front (ih right)
  | square pc front _ ih => simpa only [List.append_assoc] using Path.square pc front (ih right)
  | inverse front _ ih => simpa only [List.append_assoc] using Path.inverse front (ih right)

end Crypto.BlsFp6Inverse.X86_64
