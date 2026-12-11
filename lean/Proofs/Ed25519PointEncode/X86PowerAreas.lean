import Proofs.Ed25519PointEncode.X86PowerFrame
import Proofs.Ed25519PointEncode.ARM64MultiplyCall

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices)

local notation "childStack" => Crypto.Ed25519.FePow.X86_64.stackArea
local notation "childInput" => Crypto.Ed25519.FePow.X86_64.inputArea
local notation "childReturn" => Crypto.Ed25519.FePow.X86_64.returnArea
local notation "childOutput" => Crypto.Ed25519.FePow.X86_64.outputArea
local notation "childExponent" => Crypto.Ed25519.FePow.X86_64.exponentArea

theorem powerStackSlice {base : Val} (c : Invocation base) :
    childStack (powerEntry c.cpu) = slice (stackRegion c.cpu) 0 232 := by
  simp only [Crypto.Ed25519.FePow.X86_64.stackArea, powerEntry_sp c, slice, stackRegion, BitVec.sub_sub, BitVec.add_zero]
  rfl

theorem powerReturnSlice {base : Val} (c : Invocation base) :
    childReturn (powerEntry c.cpu) = slice (stackRegion c.cpu) 232 8 := by
  simp only [Crypto.Ed25519.FePow.X86_64.returnArea, powerEntry_sp c, slice, stackRegion]
  congr 1
  bv_omega

theorem powerOutputSlice {base : Val} (c : Invocation base) :
    childOutput (powerEntry c.cpu) = slice (stackRegion c.cpu) 240 32 := by
  simp only [Crypto.Ed25519.FePow.X86_64.outputArea, powerEntry_output c, slice, stackRegion]
  congr 1
  bv_omega

theorem powerInputSlice {base : Val} (c : Invocation base) :
    childInput (powerEntry c.cpu) = slice (inputRegion c.cpu) 64 32 := by
  simp only [Crypto.Ed25519.FePow.X86_64.inputArea, powerEntry_source c, slice, inputRegion]

theorem powerExponentIdentity {base : Val} (c : Invocation base) :
    childExponent (powerEntry c.cpu) = exponentRegion base := by
  simp only [Crypto.Ed25519.FePow.X86_64.exponentArea, powerEntry_exponent c, exponentRegion]

theorem powerAreaFits {base : Val} (c : Invocation base) :
    (childStack (powerEntry c.cpu)).Valid ∧ (childReturn (powerEntry c.cpu)).Valid ∧
    (childOutput (powerEntry c.cpu)).Valid ∧ (childInput (powerEntry c.cpu)).Valid ∧
    (childExponent (powerEntry c.cpu)).Valid := by
  rw [powerStackSlice c, powerReturnSlice c, powerOutputSlice c, powerInputSlice c, powerExponentIdentity c]
  exact ⟨slice_valid c.stackValid (by simp [stackRegion]) (by simp [stackRegion]),
    slice_valid c.stackValid (by simp [stackRegion]) (by simp [stackRegion]), slice_valid c.stackValid (by simp [stackRegion]) (by simp [stackRegion]),
    slice_valid c.inputFits (by simp [inputRegion]) (by simp [stackRegion]), c.exponentFits⟩

theorem powerAreasContained {base : Val} (c : Invocation base) (p : Val) :
    ((childStack (powerEntry c.cpu)).Contains p → (stackRegion c.cpu).Contains p) ∧
    ((childReturn (powerEntry c.cpu)).Contains p → (stackRegion c.cpu).Contains p) ∧
    ((childOutput (powerEntry c.cpu)).Contains p → (stackRegion c.cpu).Contains p) ∧
    ((childInput (powerEntry c.cpu)).Contains p → (inputRegion c.cpu).Contains p) := by
  rw [powerStackSlice c, powerReturnSlice c, powerOutputSlice c, powerInputSlice c]
  exact ⟨slice_inside c.stackValid (by simp [stackRegion]) (by simp [stackRegion]) p,
    slice_inside c.stackValid (by simp [stackRegion]) (by simp [stackRegion]) p,
    slice_inside c.stackValid (by simp [stackRegion]) (by simp [stackRegion]) p,
    slice_inside c.inputFits (by simp [inputRegion]) (by simp [stackRegion]) p⟩

theorem powerWritableDisjoint {base : Val} (c : Invocation base) :
    (childStack (powerEntry c.cpu)).Disjoint (childReturn (powerEntry c.cpu)) ∧
    (childStack (powerEntry c.cpu)).Disjoint (childOutput (powerEntry c.cpu)) ∧
    (childOutput (powerEntry c.cpu)).Disjoint (childReturn (powerEntry c.cpu)) := by
  rw [powerStackSlice c, powerReturnSlice c, powerOutputSlice c]
  refine ⟨disjointSlices c.stackValid (by simp [stackRegion]) (by simp [stackRegion]) (by decide) (by decide) (by decide),
    disjointSlices c.stackValid (by simp [stackRegion]) (by simp [stackRegion]) (by decide) (by decide) (by decide), ?_⟩
  intro p h
  exact disjointSlices (lo := 232) (lowCount := 8) (hi := 240) (highCount := 32) c.stackValid
    (by simp [stackRegion]) (by simp [stackRegion]) (by decide) (by decide) (by decide) p h.symm

end Crypto.Ed25519.PointEncode.X86_64
