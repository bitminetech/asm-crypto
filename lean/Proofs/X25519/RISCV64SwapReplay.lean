import Proofs.X25519.RISCV64FieldReplay
import Proofs.X25519.RISCV64Round

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (execute observations)
open Crypto.X25519.Ladder.ARM64 (slot_valid different_slots)
open Crypto.X25519Cswap (fieldRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (allPerm_true_iff)

theorem InverseArea.fields_valid {s : CPU} (area : InverseArea s) :
    (⟨s.reg 2, 512⟩ : Region).Valid := by
  have place : (⟨s.reg 2, 512⟩ : Region) = regionSlice (inverseArea (s.reg 2)) 240 512 := by
    unfold regionSlice inverseArea
    rw [show (s.reg 2 - 240#64 + 240#64) = s.reg 2 from BitVec.sub_add_cancel _ _]
  rw [place]
  exact regionSlice_valid _ _ _ area.valid (by change 240 + 512 ≤ 752; decide)

theorem area_slot_contains {s : CPU} (area : InverseArea s) (slot : Slot) (p : Addr)
    (hit : (fieldRegion (s.reg 2 + BitVec.ofNat 64 slot.offset)).Contains p) :
    (inverseArea (s.reg 2)).Contains p := by
  have location : fieldRegion (s.reg 2 + BitVec.ofNat 64 slot.offset) =
      regionSlice (inverseArea (s.reg 2)) (240 + slot.offset) 32 := by
    unfold fieldRegion regionSlice
    rw [InverseArea.at_slot (s := s) slot]
  rw [location] at hit
  exact regionSlice_inside _ _ _ area.valid (by change 240 + slot.offset + 32 ≤ 752; cases slot <;> decide) p hit

def swapEvents (i : Fin 24) (s : CPU) : List (List Access) :=
  callEvents i s ++ observations Crypto.X25519Cswap.RISCV64.code (called i s)

theorem call_swap_native {base : Addr} {s : CPU} {i : Fin 24} {left right : Slot}
    (pc : s.pc = base + BitVec.ofNat 64 (prepareOffset i)) (even : base.toNat % 2 = 0)
    (images : NativeImages base s) (area : InverseArea s) (different : left ≠ right)
    (plan : argumentsAt i = ⟨.cswap, [left, right], true⟩) :
    NativePath base s (swapEvents i s) (execute Crypto.X25519Cswap.RISCV64.code (called i s)) := by
  have effect := call_effect base i s pc
  have target : (called i s).pc = (Image.leaf .cswap).address base := by
    rw [effect.target, plan]
    rfl
  have ls : (called i s).reg 10 = s.reg 2 + BitVec.ofNat 64 left.offset :=
    effect.arguments 0 left (by rw [plan]; rfl)
  have rs : (called i s).reg 11 = s.reg 2 + BitVec.ofNat 64 right.offset :=
    effect.arguments 1 right (by rw [plan]; rfl)
  have grants : Crypto.X25519Cswap.RISCV64.FieldAccess (called i s) := by
    refine ⟨?_, ls ▸ area.slot_align left, rs ▸ area.slot_align right, ?_, ?_, ?_, ?_⟩
    · rw [ls, rs]
      exact ⟨slot_valid left area.fields_valid, slot_valid right area.fields_valid, different_slots different⟩
    · rw [effect.memory, ls]
      exact fun p hit => area.read p (area_slot_contains area left p hit)
    · rw [effect.memory, rs]
      exact fun p hit => area.read p (area_slot_contains area right p hit)
    · rw [effect.memory, ls]
      exact fun p hit => area.write p (area_slot_contains area left p hit)
    · rw [effect.memory, rs]
      exact fun p hit => area.write p (area_slot_contains area right p hit)
  have code := (images.fields even).at_call effect
  obtain ⟨_, trace⟩ := Crypto.X25519Cswap.RISCV64.native _ grants target (code.bytes .cswap) (code.rights .cswap)
  have body := NativePath.of_poly (image := .leaf .cswap) trace rfl (code.bytes .cswap) (code.rights .cswap)
  unfold swapEvents callEvents
  rw [← trace.observations_eq]
  exact (top_native_call i pc (images.grants .top even)).append body

theorem SwapPair.replayed {base : Addr} {s out : CPU} {i j : Fin 24} {swap : Bool}
    (pair : SwapPair base i j swap s out) (pc : s.pc = base + BitVec.ofNat 64 (prepareOffset i))
    (even : base.toNat % 2 = 0) (images : NativeImages base s) (area : InverseArea s)
    (x : argumentsAt i = ⟨.cswap, [.x2, .x3], true⟩)
    (z : argumentsAt j = ⟨.cswap, [.z2, .z3], true⟩)
    (adjacent : callOffset i + 4 = prepareOffset j) :
    ∃ events, NativePath base s events out := by
  obtain ⟨mid, fx, fz, midEq, outEq⟩ := pair.parts
  have replay := call_swap_native pc even images area (by decide) x
  have first : NativePath base s (swapEvents i s) mid := midEq ▸ replay
  have next := fx.ret
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 4 = (4 : Addr) from rfl, ← BitVec.ofNat_add, adjacent] at next
  have sp := fx.kept 2 (by simp [holdsWorkRegister])
  have second := call_swap_native next even (first.images images) (area.keep first sp) (by decide) z
  exact ⟨_, first.append (outEq ▸ second)⟩

end Crypto.X25519.Ladder.RISCV64
