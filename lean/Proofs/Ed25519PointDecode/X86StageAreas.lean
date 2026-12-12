import Proofs.Ed25519PointDecode.X86Placement

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Add (fieldRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices alignedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)

inductive Slot
  | local (off : Nat)
  | literal (off : Nat)
  | result
  deriving DecidableEq

def Slot.area {base : Val} (c : Caller base) : Slot → Region
  | .local off => slice (storage c.cpu) (240 + off) 32
  | .literal off => slice (linkedArea base) off 32
  | .result => slice (callerOutput c.cpu) 96 32

def Slot.Literal (s : Slot) : Prop := ∃ off ∈ [coefficientOffset, exponentOffset, sqrtMinusOneOffset], s = .literal off

def Slot.Valid : Slot → Prop
  | .local off => off % 32 = 0 ∧ off + 32 ≤ 352
  | .literal off => off ∈ [coefficientOffset, exponentOffset, sqrtMinusOneOffset]
  | .result => True

def Slot.Writable : Slot → Bool
  | .literal _ => false
  | _ => true

def Slot.Readable : Slot → Bool
  | .result => false
  | _ => true

instance (s : Slot) : Decidable s.Valid := by cases s <;> unfold Slot.Valid <;> infer_instance

structure Placement (base : Val) (c : Caller base) (s : Cpu) : Prop where
  stack : s.regs.get .rsp = frameBase c.cpu
  output : s.regs.get .rbx = c.cpu.regs.get .rsi
  live : s.ms = none
  images : ∀ r : Routine, loaded r.image (r.address base) s

def LiteralSelected (s : Cpu) (c : Caller base) (corrected : Bool) : Prop :=
  s.regs.get .r12 = ((Slot.local (if corrected then 160 else 32)).area c).base

def leftSlot (i : Fin fieldStages.size) (corrected : Bool) : Slot :=
  if i.val = 19 then .local (if corrected then 160 else 32)
  else match i.val with
  | 0 | 22 => .local (if i.val = 22 then 96 else 0)
  | 1 | 3 | 5 | 7 | 12 | 18 => .local 32
  | 2 | 8 | 10 | 15 => .local 96
  | 4 => .local 64
  | 6 => .local 128
  | 9 => .local 192
  | 11 | 21 => .local 160
  | 13 => .local 224
  | 14 | 17 => .local 256
  | _ => .local 288

def rightSlot (i : Fin fieldStages.size) : Slot :=
  match i.val with
  | 0 | 22 => .local 0
  | 1 => .literal coefficientOffset
  | 2 | 3 => .local 320
  | 4 | 5 | 7 | 13 => .local 64
  | 6 => .local 128
  | 8 | 11 => .local 256
  | 9 => .literal exponentOffset
  | 10 | 16 => .local 128
  | 12 => .local 32
  | 18 => .literal sqrtMinusOneOffset
  | _ => .local 96

def destinationSlot (i : Fin fieldStages.size) : Slot :=
  match i.val with
  | 0 | 4 | 6 | 11 => .local 32
  | 1 | 3 | 19 | 21 => .local 96
  | 2 => .local 64
  | 5 | 15 => .local 128
  | 7 | 9 | 13 | 16 => .local 256
  | 8 | 17 => .local 192
  | 10 | 18 | 20 => .local 160
  | 12 | 14 => .local 224
  | _ => .result

def destinationRegister (i : Fin fieldStages.size) : GPR :=
  if (stageAt i).operation = .freeze then .rsi else .rdx

set_option maxRecDepth 14000 in
theorem validSlots (i : Fin fieldStages.size) (corrected : Bool) :
    (leftSlot i corrected).Valid ∧ (rightSlot i).Valid ∧ (destinationSlot i).Valid ∧
    (leftSlot i corrected).Readable = true ∧ (rightSlot i).Readable = true ∧
    (destinationSlot i).Writable = true ∧ leftSlot i corrected ≠ destinationSlot i ∧
    ((stageAt i).operation ≠ .freeze → rightSlot i ≠ destinationSlot i) := by
  fin_cases i <;> cases corrected <;> decide +kernel

private theorem localAddress {base : Val} (c : Caller base) (s : Cpu) (placement : Placement base c s)
    (off : Nat) : ((Slot.local off).area c).base = s.regs.get .rsp + BitVec.ofNat 64 off := by
  change (storage c.cpu).base + BitVec.ofNat 64 (240 + off) = _
  rw [placement.stack, frameBase_eq, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 10000000 in
theorem argumentAreas {base : Val} (c : Caller base) (s : Cpu) (placement : Placement base c s)
    (i : Fin fieldStages.size) (corrected : Bool)
    (selected : i.val = 19 → LiteralSelected s c corrected) :
    ((stageAt i).argument .rdi).address base s = ((leftSlot i corrected).area c).base ∧
    ((stageAt i).operation ≠ .freeze →
      ((stageAt i).argument .rsi).address base s = ((rightSlot i).area c).base) ∧
    ((stageAt i).argument (destinationRegister i)).address base s = ((destinationSlot i).area c).base := by
  have stk := localAddress c s placement
  have out := placement.output
  fin_cases i <;> (
    simp (config := {decide := true}) [leftSlot, rightSlot, destinationSlot, destinationRegister, stageAt,
      fieldStages, FieldStage.argument, Argument.address, stk, out, Slot.area, slice, linkedArea, callerOutput,
      frameBase_eq, placement.stack, BitVec.ofNat_add, BitVec.add_assoc, BitVec.reduceAdd]
    try exact (selected rfl).trans (by cases corrected <;> rfl)
  )

end Crypto.Ed25519.PointDecode.X86_64
