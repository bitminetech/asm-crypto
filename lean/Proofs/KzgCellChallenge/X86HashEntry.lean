import Proofs.KzgCellChallenge.X86CallEdge

set_option autoImplicit false

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ShaResources)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (callBorrow callRead_protected frameBase codeEnd ImageLoaded)

structure HashABI (args : Inputs) (outer inner : Cpu) : Prop where
  input : inner.regs.get .rdi = outer.regs.get .rdx
  output : inner.regs.get .rsi = (args.digest (outer.regs.get .rdx)).base
  stack : inner.regs.get .rsp = outer.regs.get .rsp - 64#64

private theorem child_stack {args : Inputs} {s t : Cpu} (abi : HashABI args s t) :
    Crypto.X86_64.stackRegion t = regionSlice (frame s) 0 512 := by
  unfold Crypto.X86_64.stackRegion frameBase regionSlice frame
  rw [abi.stack, BitVec.sub_sub, BitVec.add_zero]
  rfl

private theorem child_input {args : Inputs} {s t : Cpu} (abi : HashABI args s t) :
    Crypto.X86_64.inputRegion t (args.input 0).bytes = args.input (s.regs.get .rdx) := by
  unfold Crypto.X86_64.inputRegion Inputs.input input regionSlice workspace
  rw [abi.input]
  simp only [BitVec.add_zero]

private theorem child_output {args : Inputs} {s t : Cpu} (abi : HashABI args s t) :
    Crypto.X86_64.outputRegion t = args.digest (s.regs.get .rdx) := by
  unfold Crypto.X86_64.outputRegion
  rw [abi.output]
  rfl

theorem hash_resources {image : Image} {base : Val} (c : Invocation image base) (s : Cpu)
    (slow : image.accelerated = false) (abi : HashABI c.args c.cpu s) (imageLoaded : ImageLoaded (callTarget image base true) s.mem) :
    ShaResources (callTarget image base true) s c.args.sha (c.args.input 0).bytes c.authority := by
  let work := c.args.work (c.cpu.regs.get .rdx)
  let frameRegion := frame c.cpu
  let input := Crypto.X86_64.inputRegion s (c.args.input 0).bytes
  let output := Crypto.X86_64.outputRegion s
  let saved := Crypto.X86_64.stackRegion s
  let sha := Crypto.X86_64.imageRegion (callTarget image base true)
  have hs : sha = hashRegion image base := by
    simp [sha, callTarget, Crypto.X86_64.imageRegion, hashRegion, hashBytes, slow]
  have wmem : work ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) frameRegion := by simp [work, frameRegion, exclusive]
  have smem : frameRegion ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) frameRegion := by simp [work, frameRegion, exclusive]
  have hmem : sha ∈ shared c.request (codeRegions image base c.cpu) := by rw [hs]; simp [shared, codeRegions, executableRegions]
  have w : work.Valid := c.geometry.valid _ (List.mem_append_right _ wmem)
  have f : (frame c.cpu).Valid := c.geometry.valid _ (List.mem_append_right _ smem)
  have h : sha.Valid := c.geometry.valid _ (List.mem_append_left _ hmem)
  have iSub : ∀ p, input.Contains p → work.Contains p := by
    intro p hit
    change (Crypto.X86_64.inputRegion s (c.args.input 0).bytes).Contains p at hit
    rw [child_input abi] at hit
    exact input_inside w p hit
  have oSub : ∀ p, output.Contains p → work.Contains p := by
    intro p hit
    change (Crypto.X86_64.outputRegion s).Contains p at hit
    rw [child_output abi] at hit
    exact digest_inside w p hit
  have sSub : ∀ p, saved.Contains p → (frame c.cpu).Contains p := by
    intro p hit
    change (Crypto.X86_64.stackRegion s).Contains p at hit
    rw [child_stack abi] at hit
    exact regionSlice_inside _ _ _ f (by change _ ≤ 568; decide) p hit
  have share (p : Val) (b : (callBorrow (callTarget image base true) s (c.args.input 0).bytes).shared p) :
      c.scope.protected p := by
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
  have stores (p : Val) (b : (callBorrow (callTarget image base true) s (c.args.input 0).bytes).exclusive p) :
      c.scope.exclusive p := by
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
    exact c.geometry.aligned work (List.mem_append_right _ wmem)
  · rw [child_input abi]
    exact input_valid w
  · rw [child_output abi]
    exact digest_valid w
  · rw [child_stack abi]
    exact regionSlice_valid _ _ _ f (by change _ ≤ 568; decide)
  · intro p v
    exact c.geometry.workStack p ⟨iSub p v.1, sSub p v.2⟩
  · intro p v
    exact c.geometry.readWrite _ smem _ hmem p ⟨sSub p v.2, v.1⟩
  · intro p v
    exact c.geometry.workStack p ⟨oSub p v.2, sSub p v.1⟩
  · intro p v
    exact c.geometry.readWrite _ wmem _ hmem p ⟨oSub p v.2, v.1⟩
  · rw [child_input abi, child_output abi]
    exact digest_separate w
  · exact fun p hit => c.canonicalData p (.inl ⟨_, hmem, hit⟩)
  · intro p hit
    exact c.canonicalData p (hit.elim (share p) fun owned => .inr (stores p owned))
  · intro p hit
    exact c.readable p ((callRead_protected hit).elim (share p) fun owned => .inr (stores p owned))
  · exact fun p hit => c.writable p (stores p hit)
  · intro j within
    exact c.executable sha (by rw [hs]; simp [executableRegions]) _
      (caller_region_contains_offset sha h j (lt_of_lt_of_le within imageWithin))

end Crypto.Kzg.CellChallenge.X86_64
