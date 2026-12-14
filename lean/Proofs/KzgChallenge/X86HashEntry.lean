import Proofs.KzgChallenge.X86Invocation

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ShaResources)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (callBorrow callRead_protected frameBase codeEnd ImageLoaded)

structure HashABI (outer inner : Cpu) : Prop where
  input : inner.regs.get .rdi = scratchData outer
  output : inner.regs.get .rsi = scratchData outer + 131200#64
  stack : inner.regs.get .rsp = outer.regs.get .rsp - 64#64

private theorem child_stack {s t : Cpu} (abi : HashABI s t) :
    Crypto.X86_64.stackRegion t = regionSlice (ownedStack s) 0 512 := by
  unfold Crypto.X86_64.stackRegion frameBase regionSlice ownedStack
  rw [abi.stack, BitVec.sub_sub, BitVec.add_zero]
  rfl

private theorem child_input {s t : Cpu} (abi : HashABI s t) :
    Crypto.X86_64.inputRegion t 131200 = hashInput (scratchData s) := by
  unfold Crypto.X86_64.inputRegion hashInput regionSlice workspace
  rw [abi.input, BitVec.add_zero]

private theorem child_output {s t : Cpu} (abi : HashABI s t) :
    Crypto.X86_64.outputRegion t = hashOutput (scratchData s) := by
  unfold Crypto.X86_64.outputRegion hashOutput regionSlice workspace
  rw [abi.output]

theorem hash_resources {image : Image} {base : Val} (c : Invocation image base) (s : Cpu)
    (slow : image.accelerated = false) (abi : HashABI c.cpu s) (imageLoaded : ImageLoaded (callTarget image base true) s.mem) :
    ShaResources (callTarget image base true) s (message c.blob c.commitment) 131200 c.authority := by
  let input := Crypto.X86_64.inputRegion s 131200
  let output := Crypto.X86_64.outputRegion s
  let saved := Crypto.X86_64.stackRegion s
  let sha := Crypto.X86_64.imageRegion (callTarget image base true)
  have region : sha = hashRegion image base := by
    simp [sha, hashRegion, hashBytes, slow, Crypto.X86_64.imageRegion]
  have wmem : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have smem : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have hmem : sha ∈ sharedRegions image base c.cpu := by rw [region]; simp [sharedRegions]
  have w : (workRegion c.cpu).Valid := c.valid _ (List.mem_append_right _ wmem)
  have f : (ownedStack c.cpu).Valid := c.valid _ (List.mem_append_right _ smem)
  have h : sha.Valid := c.valid _ (List.mem_append_left _ hmem)
  have iSub : ∀ p, input.Contains p → (workRegion c.cpu).Contains p := by
    intro p hit
    change (Crypto.X86_64.inputRegion s 131200).Contains p at hit
    rw [child_input abi] at hit
    exact regionSlice_inside _ _ _ w (by change _ ≤ 131232; decide) p hit
  have oSub : ∀ p, output.Contains p → (workRegion c.cpu).Contains p := by
    intro p hit
    change (Crypto.X86_64.outputRegion s).Contains p at hit
    rw [child_output abi] at hit
    exact regionSlice_inside _ _ _ w (by change _ ≤ 131232; decide) p hit
  have sSub : ∀ p, saved.Contains p → (ownedStack c.cpu).Contains p := by
    intro p hit
    change (Crypto.X86_64.stackRegion s).Contains p at hit
    rw [child_stack abi] at hit
    exact regionSlice_inside _ _ _ f (by change _ ≤ 568; decide) p hit
  have share (p : Val) (b : (callBorrow (callTarget image base true) s 131200).shared p) :
      (scope image base c.cpu).protected p := by
    rcases b with inputHit | shaHit | retHit
    · exact .inr ⟨_, wmem, iSub p inputHit⟩
    · exact .inl ⟨_, hmem, shaHit⟩
    · refine .inr ⟨_, smem, sSub p ?_⟩
      have rel : (⟨s.regs.get .rsp, 8⟩ : Region) = regionSlice saved 504 8 := by
        unfold saved Crypto.X86_64.stackRegion frameBase regionSlice
        have slot : s.regs.get .rsp - 504#64 + 504#64 = s.regs.get .rsp := BitVec.sub_add_cancel _ _
        exact congrArg (fun a : Val => (⟨a, 8⟩ : Region)) slot.symm
      rw [rel] at retHit
      have sv : saved.Valid := by
        change (Crypto.X86_64.stackRegion s).Valid
        rw [child_stack abi]
        exact regionSlice_valid _ _ _ f (by change _ ≤ 568; decide)
      exact regionSlice_inside _ _ _ sv (by change _ ≤ 512; decide) p retHit
  have stores (p : Val) (b : (callBorrow (callTarget image base true) s 131200).exclusive p) :
      (scope image base c.cpu).exclusive p := by
    rcases b with outputHit | stackHit
    · exact ⟨_, wmem, oSub p outputHit⟩
    · refine ⟨_, smem, sSub p ?_⟩
      change (⟨frameBase s, 504⟩ : Region).Contains p at stackHit
      change (⟨frameBase s, 512⟩ : Region).Contains p
      change (frameBase s).toNat ≤ p.toNat ∧ p.toNat < (frameBase s).toNat + 504 at stackHit
      change (frameBase s).toNat ≤ p.toNat ∧ p.toNat < (frameBase s).toNat + 512
      exact ⟨stackHit.1, by have := stackHit.2; omega⟩
  have imageWithin : codeEnd ≤ Crypto.X86_64.image.size := by decide +kernel
  refine ⟨imageLoaded, ?_, ?_, ?_, ?_, ?_, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abi.stack, BitVec.toNat_sub]
    change ((2 ^ 64 - 64 + (c.cpu.regs.get .rsp).toNat) % 2 ^ 64) % 16 = 8
    have := c.availableStack
    have := c.stackAligned
    have := (c.cpu.regs.get .rsp).isLt
    omega
  · rw [abi.input]
    exact c.aligned (workRegion c.cpu) (by simp [workRegion])
  · rw [child_input abi]
    exact regionSlice_valid _ _ _ w (by change _ ≤ 131232; decide)
  · rw [child_output abi]
    exact regionSlice_valid _ _ _ w (by change _ ≤ 131232; decide)
  · rw [child_stack abi]
    exact regionSlice_valid _ _ _ f (by change _ ≤ 568; decide)
  · intro p v
    exact c.stackWork p ⟨sSub p v.2, iSub p v.1⟩
  · intro p v
    exact c.borrow _ smem _ hmem p ⟨sSub p v.2, v.1⟩
  · intro p v
    exact c.stackWork p ⟨sSub p v.1, oSub p v.2⟩
  · intro p v
    exact c.borrow _ wmem _ hmem p ⟨oSub p v.2, v.1⟩
  · rw [child_input abi, child_output abi]
    exact hash_regions_disjoint _ w
  · exact fun p hit => c.canonicalData p (.inl ⟨_, hmem, hit⟩)
  · intro p hit
    exact c.canonicalData p (hit.elim (share p) fun owned => .inr (stores p owned))
  · intro p hit
    exact c.readable p ((callRead_protected hit).elim (share p) fun owned => .inr (stores p owned))
  · exact fun p hit => c.writable p (stores p hit)
  · intro j within
    exact c.execute sha (by rw [region]; simp) _
      (caller_region_contains_offset sha h j (lt_of_lt_of_le within imageWithin))

end Crypto.Kzg.Challenge.X86_64
