import Proofs.BlsFp12Inverse.X86Fragments
import Proofs.BlsFp6Inverse.X86Linked
import Proofs.BlsFp6SubStandard.X86Linked
import Proofs.BlsFp6MulStandard.X86Linked
import Proofs.BlsFp6NegStandard.X86Replay
import Proofs.BlsFp6MulVStandard.X86Linked

namespace Crypto.BlsFp12Inverse.X86_64

variable [FeatureProfile]

scoped instance : BlsFp6Inverse.X86_64.FeatureProfile := ⟨hasADX⟩
scoped instance : BlsFp6MulStandard.X86_64.FeatureProfile := ⟨hasADX⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.FieldReplay (Replay fetch)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

def stackBytes : Nat := 2344

def frame (s : Cpu) : Region := ⟨s.regs.get .rsp - 2344#64, stackBytes⟩

def layout (s : Cpu) : Layout :=
  ⟨fun g => match g with
    | .input => s.regs.get .rdi
    | .scratch => s.regs.get .rsp - 632#64
    | .result => s.regs.get .rsi,
    ⟨(frame s).base, 1712⟩⟩

def anchor (s : Cpu) (delta : Int) : Cpu := {s with rip := s.rip + BitVec.ofInt 64 delta}

def inverseBase (s : Cpu) : Val := (anchor s x86InverseDelta).rip

inductive Image where
  | wrapper
  | multiply (which : BlsFp6MulStandard.X86_64.Image)
  | subtract (which : BlsFp6SubStandard.X86_64.ImageId)
  | rotate (which : BlsFp6MulVStandard.X86_64.SegmentId)
  | negate (which : BlsFp6NegStandard.X86_64.Image)
  | inverse (which : BlsFp6Inverse.X86_64.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => selectedInstructions
  | .multiply r => r.bytes
  | .subtract r => (BlsFp6SubStandard.X86_64.family hasADX 0#64).bytes r
  | .rotate r => (BlsFp6MulVStandard.X86_64.family hasADX 0#64).bytes r
  | .negate r => r.bytes
  | .inverse r => r.bytes

def Image.address (s : Cpu) : Image → Val
  | .wrapper => s.rip
  | .multiply r => r.address (anchor s x86MulDelta)
  | .subtract r => (BlsFp6SubStandard.X86_64.family hasADX (anchor s (if hasADX then x86ShaSubDelta else x86SubDelta)).rip).address r
  | .rotate r => (BlsFp6MulVStandard.X86_64.family hasADX (anchor s x86RotateDelta).rip).address r
  | .negate r => r.address (anchor s (if hasADX then x86ShaNegDelta else x86NegDelta))
  | .inverse r => r.address (anchor s x86InverseDelta)

def Image.region (s : Cpu) (image : Image) : Region :=
  ⟨image.address s, byteLength image.bytes⟩

def callEvent (site : Site) (off : Nat) (s : Cpu) : Event :=
  (s.rip, call site off, [⟨true, s.regs.get .rsp - 8#64, 8⟩])

abbrev decoder := Crypto.P256.ModAdd.X86_64.decodeChunk

inductive Path (start : Cpu) (a : Authority) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : Path start a s [] s
  | localSegment {curr next out : Cpu} {ops : List Instr} {head rest : List Event}
      (first : Replay decoder selectedInstructions start.rip a curr ops head next)
      (last : Path start a next rest out) : Path start a curr (head ++ rest) out
  | call {curr out : Cpu} {events : List Event} (site : Site) (off : Nat)
      (live : curr.ms = none)
      (fetched : fetch decoder selectedInstructions start.rip curr = some (X86_64.call site off))
      (atCall : curr.rip = start.rip + BitVec.ofNat 64 off)
      (target : canonical (callee site start.rip) = true)
      (grants : PermittedAccesses a curr (X86_64.call site off) (callEvent site off curr).2.2)
      (tail : Path start a (callState site off start.rip curr) events out) :
    Path start a curr (callEvent site off curr :: events) out
  | multiply {child curr next out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start x86MulDelta).rip)
      (first : BlsFp6MulStandard.X86_64.Path child a curr head next)
      (last : Path start a next rest out) : Path start a curr (head ++ rest) out
  | subtract {child curr next out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start (if hasADX then x86ShaSubDelta else x86SubDelta)).rip)
      (first : Crypto.X86_64.Linked.LinkedReplay (BlsFp6SubStandard.X86_64.family hasADX child.rip) a curr head next)
      (last : Path start a next rest out) : Path start a curr (head ++ rest) out
  | rotate {child curr next out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start x86RotateDelta).rip)
      (first : Crypto.X86_64.Linked.LinkedReplay (BlsFp6MulVStandard.X86_64.family hasADX child.rip) a curr head next)
      (last : Path start a next rest out) : Path start a curr (head ++ rest) out
  | negate {child curr next out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start (if hasADX then x86ShaNegDelta else x86NegDelta)).rip)
      (first : BlsFp6NegStandard.X86_64.Path child a curr head next)
      (last : Path start a next rest out) : Path start a curr (head ++ rest) out
  | inverse {child curr next out : Cpu} {head rest : List Event}
      (located : child.rip = (anchor start x86InverseDelta).rip)
      (first : BlsFp6Inverse.X86_64.Path child a curr head next)
      (last : Path start a next rest out) : Path start a curr (head ++ rest) out

theorem Path.append {start curr next out : Cpu} {a : Authority} {head rest : List Event}
    (left : Path start a curr head next) (right : Path start a next rest out) :
    Path start a curr (head ++ rest) out := by
  induction left with
  | nil => exact right
  | call site off live fetched pc valid grants _ ih => exact .call site off live fetched pc valid grants (ih right)
  | localSegment front _ ih => simpa only [List.append_assoc] using Path.localSegment front (ih right)
  | multiply pc front _ ih => simpa only [List.append_assoc] using Path.multiply pc front (ih right)
  | subtract pc front _ ih => simpa only [List.append_assoc] using Path.subtract pc front (ih right)
  | rotate pc front _ ih => simpa only [List.append_assoc] using Path.rotate pc front (ih right)
  | negate pc front _ ih => simpa only [List.append_assoc] using Path.negate pc front (ih right)
  | inverse pc front _ ih => simpa only [List.append_assoc] using Path.inverse pc front (ih right)

end Crypto.BlsFp12Inverse.X86_64
