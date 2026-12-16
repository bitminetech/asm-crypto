import Proofs.Ed25519Sign.X86Reduction
import Proofs.Ed25519ScalarMul.X86Ambient

namespace Crypto.Ed25519.Sign.X86_64.Product

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice frame_base_end)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.Sign.X86_64.Multiply (slice_members)
open Crypto.Ed25519.ScalarMul.X86_64
  (Readable leftRegion rightRegion resultRegion tableRegion codeRegion scratchRegion stackRegion linkRegion
    callScope reordered public_trace)
open Crypto.Ed25519.ScalarMul.X86_64.Standard (Invocation clipped Result serialResult)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModMul.X86_64 (readLimbs PublicPointers)
open Crypto.Ed25519.ScalarReduce.X86_64 (poolRegion)

open private lea_based mov_effect from Proofs.Ed25519Sign.X86Stages

set_option maxRecDepth 1800
set_option Elab.async false
set_option maxHeartbeats 80000

inductive Slot | challenge | unscale

def Slot.stage : Slot → Stage
  | .challenge => .challengeMultiply
  | .unscale => .unscale

def Slot.left : Slot → Nat
  | .challenge => 0
  | .unscale => 320

def Slot.dest : Slot → Nat
  | .challenge => 320
  | .unscale => 128

def Slot.right (slot : Slot) (s : Cpu) : Val :=
  match slot with
  | .challenge => s.regs.get .rsp + 288#64
  | .unscale => s.regs.get .r12 + 72#64

abbrev address (base : Val) := childBase base .challengeMultiply

theorem code_place (base : Val) :
    Crypto.Ed25519.ScalarReduce.X86_64.Text.address (Reduction.address base) .multiply = address base := by
  simp only [Crypto.Ed25519.ScalarReduce.X86_64.Text.address, childBase, BitVec.add_assoc]
  rfl

theorem dispatch_shape (slot : Slot) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true) :
    let t := childEntry slot.stage s
    t.rip = address base ∧ t.regs.get .rsp = s.regs.get .rsp - 8#64 ∧ t.ms = none ∧
    t.regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 slot.left ∧
    t.regs.get .rsi = slot.right s ∧
    t.regs.get .rdx = s.regs.get .r12 ∧
    t.regs.get .rcx = s.regs.get .rsp + BitVec.ofNat 64 slot.dest := by
  have location : childBase base slot.stage = address base := by cases slot <;> rfl
  let ready := Crypto.ChaCha20.X86_64.execute (stageSetup slot.stage) s
  have ptrs :
      ready.regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 slot.left ∧
      ready.regs.get .rsi = slot.right s ∧
      ready.regs.get .rdx = s.regs.get .r12 ∧
      ready.regs.get .rcx = s.regs.get .rsp + BitVec.ofNat 64 slot.dest := by
    cases slot <;> simp (config := {decide := true}) [ready, Slot.stage, Slot.left, Slot.dest, Slot.right,
      stageSetup, Crypto.ChaCha20.X86_64.execute, lea_based, mov_effect, live, Regs.get_set_ne]
  rw [child_dispatch_model slot.stage base s pc live (location.symm ▸ target)]
  simp only [location, setup_live slot.stage s live, Regs.get_set_same, true_and,
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdi),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rsi),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdx),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rcx)]
  exact ptrs

def rightArea (slot : Slot) (base : Val) (initial : Cpu) : Region :=
  match slot with
  | .challenge => regionSlice (frame initial) 1464 32
  | .unscale => regionSlice (poolRegion (Reduction.address base)) 72 32

theorem regions (slot : Slot) (base : Val) (initial s : Cpu)
    (parentStack : s.regs.get .rsp = initial.regs.get .rsp - 536#64)
    (table : s.regs.get .r12 = modulusBase base)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true) :
    let t := childEntry slot.stage s
    scratchRegion t = regionSlice (frame initial) 1120 48 ∧
    stackRegion t = regionSlice (frame initial) 1120 56 ∧
    linkRegion t = regionSlice (frame initial) 1168 8 ∧
    leftRegion t = regionSlice (frame initial) (1176 + slot.left) 32 ∧
    rightRegion t = rightArea slot base initial ∧
    tableRegion t = poolRegion (Reduction.address base) ∧
    resultRegion t = regionSlice (frame initial) (1176 + slot.dest) 32 := by
  obtain ⟨_, sp, _, left, right, tab, out⟩ := dispatch_shape slot base s pc live target
  let stack := initial.regs.get .rsp
  have slice (off len : Nat) (within : off ≤ 1712) :
      regionSlice (frame initial) off len = ⟨stack - BitVec.ofNat 64 (1712 - off), len⟩ :=
    stackRegion_slice stack 1712 off len within
  have sliceStack : s.regs.get .rsp - 8#64 - 48#64 = stack - 592#64 := by
    rw [parentStack, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scratchRegion, Crypto.HMACSHA256.X86_64.savedBase, sp, sliceStack, slice 1120 48 (by decide)]
  · rw [stackRegion, Crypto.HMACSHA256.X86_64.savedBase, sp, sliceStack, slice 1120 56 (by decide)]
  · rw [linkRegion, sp, parentStack, slice 1168 8 (by decide), BitVec.sub_sub]
    rfl
  · rw [leftRegion, left, parentStack, slice _ 32 (by cases slot <;> decide)]
    congr 1
    cases slot <;> simp only [Slot.left, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
  · rw [rightRegion, right]
    cases slot
    · rw [Slot.right, rightArea, parentStack, slice 1464 32 (by decide)]
      congr 1
      change stack - 536#64 + 288#64 = stack - 248#64
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
      rfl
    · rw [Slot.right, rightArea, Reduction.pool_layout, table]
      rfl
  · rw [tableRegion, tab, table, Reduction.pool_layout]
    rfl
  · rw [resultRegion, out, parentStack, slice _ 32 (by cases slot <;> decide)]
    congr 1
    cases slot <;> simp only [Slot.dest, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl

#print axioms regions

end Crypto.Ed25519.Sign.X86_64.Product
