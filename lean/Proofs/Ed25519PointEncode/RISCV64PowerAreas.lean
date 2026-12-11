import Proofs.Ed25519PointEncode.RISCV64PowerReplay
import Proofs.Ed25519PointEncode.ARM64MultiplyCall

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_inside disjointSlices)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)

local notation "childStack" => Crypto.Ed25519.FePow.RISCV64.stackRegion
local notation "childInput" => Crypto.Ed25519.FePow.RISCV64.inputRegion
local notation "childOutput" => Crypto.Ed25519.FePow.RISCV64.outputRegion
local notation "childExponent" => Crypto.Ed25519.FePow.RISCV64.exponentRegion

theorem powerEntryPC {base : Addr} (c : Invocation base) :
    (powerEntry c.cpu).pc = powerBase base := by
  rw [powerEntry, (powerArguments _).pc, (saved_effect _).1, c.entry, BitVec.add_assoc]
  rfl

theorem powerEntryLink {base : Addr} (c : Invocation base) :
    (powerEntry c.cpu).reg 1#5 = base + 50#64 := by
  rw [powerEntry, (powerArguments _).link, (saved_effect _).1, c.entry, BitVec.add_assoc]
  rfl

theorem powerEntryStack (s : CPU) : (powerEntry s).reg 2#5 = s.reg 2#5 - 208#64 := by
  rw [powerEntry, (powerArguments _).stack, (saved_effect _).2.1]
  rfl

theorem powerStackIdentity (s : CPU) :
    childStack (powerEntry s) = slice (stackRegion s) 0 272 := by
  simp only [Crypto.Ed25519.FePow.RISCV64.stackRegion, powerEntryStack, slice, stackRegion,
    BitVec.sub_sub, BitVec.add_zero]
  rfl

theorem powerInputSlice (s : CPU) :
    childInput (powerEntry s) = slice (inputRegion s) 64 32 := by
  simp only [Crypto.Ed25519.FePow.RISCV64.inputRegion, powerEntry, (powerArguments _).source,
    (saved_effect _).2.2.2, slice, inputRegion]

theorem powerOutputSlice (s : CPU) :
    childOutput (powerEntry s) = slice (stackRegion s) 272 32 := by
  simp only [Crypto.Ed25519.FePow.RISCV64.outputRegion, powerEntry, (powerArguments _).inverse,
    (saved_effect _).2.1, slice, stackRegion]
  congr 1
  change s.reg 2#5 - 208#64 = s.reg 2#5 - 480#64 + 272#64
  bv_omega

theorem powerExponentIdentity {base : Addr} (c : Invocation base) :
    childExponent (powerEntry c.cpu) = exponentRegion base := by
  simp only [Crypto.Ed25519.FePow.RISCV64.exponentRegion, powerEntry, (powerArguments _).exponent,
    (saved_effect _).1, c.entry, BitVec.add_assoc, exponentRegion]
  rfl

theorem powerAreasContained {base : Addr} (c : Invocation base) (p : Addr) :
    ((childStack (powerEntry c.cpu)).Contains p → (stackRegion c.cpu).Contains p) ∧
    ((childOutput (powerEntry c.cpu)).Contains p → (stackRegion c.cpu).Contains p) ∧
    ((childInput (powerEntry c.cpu)).Contains p → (inputRegion c.cpu).Contains p) := by
  rw [powerStackIdentity, powerOutputSlice, powerInputSlice]
  exact ⟨slice_inside c.stack.ram.noWrap (by simp [stackRegion]) (by decide) p,
    slice_inside c.stack.ram.noWrap (by simp [stackRegion]) (by decide) p,
    slice_inside c.inputRAM.noWrap (by simp [inputRegion]) (by decide) p⟩

theorem powerWritableDisjoint {base : Addr} (c : Invocation base) :
    (childStack (powerEntry c.cpu)).Disjoint (childOutput (powerEntry c.cpu)) := by
  rw [powerStackIdentity, powerOutputSlice]
  exact disjointSlices c.stack.ram.noWrap (by simp [stackRegion]) (by simp [stackRegion])
    (by decide) (by decide) (by decide)

end Crypto.Ed25519.PointEncode.RISCV64
