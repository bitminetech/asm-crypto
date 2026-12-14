import Proofs.KzgCellChallenge.RISCVInvocation

set_option autoImplicit false

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (Addr CPU callerInput callerOutput callerStack entryStack callerImage)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_aligned)
open Crypto.HMACSHA256.RISCV64 (ShaResources ShaCode)

structure HashABI (args : Inputs) (outer inner : CPU) : Prop where
  input : inner.reg 10#5 = outer.reg 12#5
  output : inner.reg 11#5 = (args.digest (outer.reg 12#5)).base
  stack : inner.reg 2#5 = outer.reg 2#5 - 112#64

private theorem child_input {args : Inputs} {outer inner : CPU} (abi : HashABI args outer inner) :
    callerInput inner (args.input 0).bytes = args.input (outer.reg 12#5) := by
  change (⟨inner.reg 10#5, (args.input 0).bytes⟩ : Region) = ⟨outer.reg 12#5 + 0#64, (args.input 0).bytes⟩
  rw [abi.input, BitVec.add_zero]

private theorem child_output {args : Inputs} {outer inner : CPU} (abi : HashABI args outer inner) :
    callerOutput inner = args.digest (outer.reg 12#5) :=
  congrArg (fun p : Addr => (⟨p, 32⟩ : Region)) abi.output

private theorem child_stack {args : Inputs} {outer inner : CPU} (abi : HashABI args outer inner) :
    callerStack inner = regionSlice (frame outer) 0 480 := by
  have h : inner.reg 2#5 - 480#64 = outer.reg 2#5 - 592#64 + 0#64 := by
    rw [abi.stack, BitVec.sub_sub, BitVec.add_zero]
    rfl
  exact congrArg (fun p : Addr => (⟨p, 480⟩ : Region)) h

private theorem digest_aligned (args : Inputs) (p : Addr) (aligned : p.toNat % 8 = 0) :
    (p + BitVec.ofNat 64 (inputExtent args.commitments.size args.entries.size)).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]
  rw [BitVec.toNat_ofNat]
  unfold inputExtent
  omega

theorem hash_resources {image : Image} {base : Addr} (c : Invocation image base) (s : CPU)
    (abi : HashABI c.args c.cpu s)
    (read : ∀ p, c.scope.protected p → s.mem.canRead p 1 = true)
    (write : ∀ p, c.scope.exclusive p → s.mem.canWrite p 1 = true) :
    ShaResources (shaBase image base) s (c.args.input 0).bytes := by
  let input := callerInput s (c.args.input 0).bytes
  let work := c.args.work (c.cpu.reg 12#5)
  let f := frame c.cpu
  let output := callerOutput s
  let stack := callerStack s
  let imageRegion := callerImage (shaBase image base)
  have wmem : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) f := by simp [work, f, exclusive]
  have smem : f ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) f := by simp [work, f, exclusive]
  have imem : imageRegion ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := by simp [imageRegion, shared, codeRegions]
  have w := c.geometry.valid work (List.mem_append_right _ wmem)
  have validFrame := c.geometry.valid f (List.mem_append_right _ smem)
  have iSub : ∀ p, input.Contains p → work.Contains p := by
    intro p hit
    change (callerInput s (c.args.input 0).bytes).Contains p at hit
    rw [child_input abi] at hit
    exact input_inside w p hit
  have oSub : ∀ p, output.Contains p → work.Contains p := by
    intro p hit
    change (callerOutput s).Contains p at hit
    rw [child_output abi] at hit
    exact digest_inside w p hit
  have sSub : ∀ p, stack.Contains p → f.Contains p := by
    intro p hit
    change (callerStack s).Contains p at hit
    rw [child_stack abi] at hit
    exact regionSlice_inside _ _ _ validFrame (by change _ ≤ 592; decide) p hit
  have aligned := c.geometry.aligned work (List.mem_append_right _ wmem)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (s.reg 10#5).toNat % 8 = 0
    rw [abi.input]
    exact aligned
  · change (s.reg 11#5).toNat % 8 = 0
    rw [abi.output]
    exact digest_aligned c.args _ aligned
  · change (s.reg 2#5).toNat % 16 = 0
    rw [abi.stack]
    exact stackRegion_aligned _ 112 c.stackAligned (by decide) (by have := c.availableStack; omega)
  · change 480 ≤ (s.reg 2#5).toNat
    rw [abi.stack, BitVec.toNat_sub]
    change 480 ≤ (2 ^ 64 - 112 + (c.cpu.reg 2#5).toNat) % 2 ^ 64
    have := c.availableStack
    have := (c.cpu.reg 2#5).isLt
    omega
  · rw [child_input abi]; exact input_valid w
  · rw [child_output abi]; exact digest_valid w
  · rw [child_output abi, child_input abi]
    intro p h
    exact digest_separate w p ⟨h.2, h.1⟩
  · intro p v
    exact c.geometry.workStack p ⟨oSub p v.1, sSub p v.2⟩
  · intro p v
    exact c.geometry.readWrite _ wmem _ imem p ⟨oSub p v.1, v.2⟩
  · intro p v
    exact c.geometry.workStack p ⟨iSub p v.2, sSub p v.1⟩
  · intro p v
    exact c.geometry.readWrite _ smem _ imem p ⟨sSub p v.1, v.2⟩
  · exact fun p hit => read p (.inr ⟨_, wmem, iSub p hit⟩)
  · exact fun p hit => write p ⟨_, wmem, oSub p hit⟩
  · exact fun p hit => read p (.inr ⟨_, smem, sSub p hit⟩)
  · exact fun p hit => write p ⟨_, smem, sSub p hit⟩

end Crypto.Kzg.CellChallenge.RISCV64
