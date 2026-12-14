import Proofs.KzgChallenge.RISCVInvocation

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (Addr CPU callerInput callerOutput callerStack entryStack callerImage)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_aligned)
open Crypto.HMACSHA256.RISCV64 (ShaResources ShaCode)

structure HashABI (outer inner : CPU) : Prop where
  input : inner.reg 10#5 = scratchData outer
  output : inner.reg 11#5 = scratchData outer + 131200#64
  stack : inner.reg 2#5 = outer.reg 2#5 - 112#64

private theorem child_input {outer inner : CPU} (abi : HashABI outer inner) :
    callerInput inner 131200 = hashInput (scratchData outer) := by
  change (⟨inner.reg 10#5, 131200⟩ : Region) = ⟨scratchData outer + 0#64, 131200⟩
  rw [abi.input, BitVec.add_zero]

private theorem child_output {outer inner : CPU} (abi : HashABI outer inner) :
    callerOutput inner = hashOutput (scratchData outer) :=
  congrArg (fun p : Addr => (⟨p, 32⟩ : Region)) abi.output

private theorem child_stack {outer inner : CPU} (abi : HashABI outer inner) :
    callerStack inner = regionSlice (ownedStack outer) 0 480 := by
  have h : inner.reg 2#5 - 480#64 = outer.reg 2#5 - 592#64 + 0#64 := by
    rw [abi.stack, BitVec.sub_sub, BitVec.add_zero]
    rfl
  exact congrArg (fun p : Addr => (⟨p, 480⟩ : Region)) h

private theorem digest_aligned (p : Addr) (aligned : p.toNat % 8 = 0) :
    (p + 131200#64).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]
  change ((p.toNat + 131200) % 2 ^ 64) % 8 = 0
  omega

theorem hash_resources {image : Image} {base : Addr} (c : Invocation image base) (s : CPU)
    (abi : HashABI c.cpu s)
    (read : ∀ p, (scope image base c.cpu).protected p → s.mem.canRead p 1 = true)
    (write : ∀ p, (scope image base c.cpu).exclusive p → s.mem.canWrite p 1 = true) :
    ShaResources (hashTarget image base) s 131200 := by
  let input := callerInput s 131200
  let output := callerOutput s
  let stack := callerStack s
  let imageRegion := callerImage (hashTarget image base)
  have wmem : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have smem : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have imem : imageRegion ∈ sharedRegions image base c.cpu := by simp [imageRegion, sharedRegions]
  have w := c.valid (workRegion c.cpu) (List.mem_append_right _ wmem)
  have f := c.valid (ownedStack c.cpu) (List.mem_append_right _ smem)
  have iSub : ∀ p, input.Contains p → (workRegion c.cpu).Contains p := by
    intro p hit
    change (callerInput s 131200).Contains p at hit
    rw [child_input abi] at hit
    exact regionSlice_inside _ _ _ w (by change _ ≤ 131232; decide) p hit
  have oSub : ∀ p, output.Contains p → (workRegion c.cpu).Contains p := by
    intro p hit
    change (callerOutput s).Contains p at hit
    rw [child_output abi] at hit
    exact regionSlice_inside _ _ _ w (by change _ ≤ 131232; decide) p hit
  have sSub : ∀ p, stack.Contains p → (ownedStack c.cpu).Contains p := by
    intro p hit
    change (callerStack s).Contains p at hit
    rw [child_stack abi] at hit
    exact regionSlice_inside _ _ _ f (by change _ ≤ 592; decide) p hit
  have aligned := c.aligned (workRegion c.cpu) (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (s.reg 10#5).toNat % 8 = 0
    rw [abi.input]
    exact aligned
  · change (s.reg 11#5).toNat % 8 = 0
    rw [abi.output]
    exact digest_aligned _ aligned
  · change (s.reg 2#5).toNat % 16 = 0
    rw [abi.stack]
    exact stackRegion_aligned _ 112 c.stackAligned (by decide) (by have := c.availableStack; omega)
  · change 480 ≤ (s.reg 2#5).toNat
    rw [abi.stack, BitVec.toNat_sub]
    change 480 ≤ (2 ^ 64 - 112 + (c.cpu.reg 2#5).toNat) % 2 ^ 64
    have := c.availableStack
    have := (c.cpu.reg 2#5).isLt
    omega
  · rw [child_input abi]; exact regionSlice_valid _ _ _ w (by change _ ≤ 131232; decide)
  · rw [child_output abi]; exact regionSlice_valid _ _ _ w (by change _ ≤ 131232; decide)
  · rw [child_output abi, child_input abi]
    intro p h
    exact hash_regions_disjoint _ w p ⟨h.2, h.1⟩
  · intro p v
    exact c.stackWork p ⟨sSub p v.2, oSub p v.1⟩
  · intro p v
    exact c.borrow _ wmem _ imem p ⟨oSub p v.1, v.2⟩
  · intro p v
    exact c.stackWork p ⟨sSub p v.1, iSub p v.2⟩
  · intro p v
    exact c.borrow _ smem _ imem p ⟨sSub p v.1, v.2⟩
  · exact fun p hit => read p (.inr ⟨_, wmem, iSub p hit⟩)
  · exact fun p hit => write p ⟨_, wmem, oSub p hit⟩
  · exact fun p hit => read p (.inr ⟨_, smem, sSub p hit⟩)
  · exact fun p hit => write p ⟨_, smem, sSub p hit⟩

end Crypto.Kzg.Challenge.RISCV64
