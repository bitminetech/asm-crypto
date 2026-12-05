import Proofs.KzgDomain.X86SecondEntry

set_option autoImplicit false

namespace Crypto.Kzg.Domain.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Kzg.RootsOfUnity.X86_64 (restrict restrict_scoped)
open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.X86_64 (codeRegion stackRegion scratchRegion linkRegion callScope)

structure ReversalReady (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = reversalBase base
  live : t.ms = none
  stack : t.regs.get .rsp = childStack s
  dest : t.regs.get .rdi = s.regs.get .rdi
  length : t.regs.get .rsi = 4096#64
  stride : t.regs.get .rdx = 32#64
  link : t.mem.readSize .q (t.regs.get .rsp) = base + 45#64
  code : Crypto.Poly1305.X86_64.loaded Crypto.KzgBitReversal.x86Instructions (reversalBase base) t

theorem reversal_stack_area {base : Val} {s t : Cpu} (ready : ReversalReady base s t) :
    stackRegion t = regionSlice (frame s) 240 64 := by
  unfold stackRegion
  rw [ready.stack, childStack, BitVec.sub_sub]
  change (⟨s.regs.get .rsp - 120#64, 64⟩ : Region) = regionSlice (Crypto.HMACSHA256.stackRegion (s.regs.get .rsp) 360) 240 64
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]

theorem reversal_scratch_area {base : Val} {s t : Cpu} (ready : ReversalReady base s t) :
    scratchRegion t = regionSlice (frame s) 240 56 := by
  unfold scratchRegion
  rw [reversal_stack_area ready]
  rfl

private theorem reversal_link_area {base : Val} {s t : Cpu} (ready : ReversalReady base s t) :
    linkRegion t = childLink s := by
  unfold linkRegion
  rw [ready.stack]
  have eq := child_link_base s
  change (⟨childStack s, 8⟩ : Region) = ⟨(childLink s).base, 8⟩
  rw [eq]

theorem reversal_array {base : Val} {s t : Cpu} (ready : ReversalReady base s t) :
    arena (t.regs.get .rdi) 12 32 = table s := by
  rw [ready.dest]
  rfl

theorem Invocation.reversal_stack_inside {base : Val} {s t : Cpu} (c : Invocation base s)
    (ready : ReversalReady base s t) : ∀ p, (stackRegion t).Contains p → (frame s).Contains p := by
  rw [reversal_stack_area ready]
  exact regionSlice_inside _ _ _ c.frame_valid (by change 240 + 64 ≤ 360; decide)

theorem Invocation.reversal_use {base : Val} {s t : Cpu} (c : Invocation base s)
    (ready : ReversalReady base s t) :
    ∀ p, (callScope (reversalBase base) 12 32 t).exclusive p → (scope base s).exclusive p := by
  intro p h
  rcases h with out | scratch
  · exact .inr (reversal_array ready ▸ out)
  · rw [reversal_scratch_area ready] at scratch
    exact .inl (regionSlice_inside _ _ _ c.frame_valid (by change 240 + 56 ≤ 360; decide) p scratch)

private theorem Invocation.reverse_code_listed {base : Val} {s : Cpu} (_ : Invocation base s) :
    Crypto.KzgBitReversal.X86_64.codeRegion (reversalBase base) ∈ fixedRegions base s :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem Invocation.reversal_protected {base : Val} {s t : Cpu} (c : Invocation base s)
    (ready : ReversalReady base s t) :
    ∀ p, (callScope (reversalBase base) 12 32 t).protected p → (scope base s).protected p := by
  rintro p ((code | link) | exclusive)
  · exact .inl ⟨_, c.reverse_code_listed, code⟩
  · exact .inr (.inl (c.link_in_frame p (reversal_link_area ready ▸ link)))
  · exact .inr (c.reversal_use ready p exclusive)

private theorem region_offset (r : Region) (_valid : r.Valid) (p : Val) (inside : r.Contains p) :
    ∃ i < r.bytes, p = r.base + BitVec.ofNat 64 i := by
  have positions := inside
  change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + r.bytes at positions
  let i := p.toNat - r.base.toNat
  have fits : i < r.bytes := by dsimp [i]; omega
  refine ⟨i, fits, ?_⟩
  apply BitVec.eq_of_toNat_eq
  have sum : r.base.toNat + i = p.toNat := by dsimp [i]; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by dsimp [i]; have := p.isLt; omega),
    sum, Nat.mod_eq_of_lt p.isLt]

set_option maxHeartbeats 3600000 in
noncomputable def Invocation.native_reversal {base : Val} {s t : Cpu} (c : Invocation base s) (ready : ReversalReady base s t) :
    Crypto.KzgBitReversal.X86_64.Invocation (reversalBase base) := by
  let borrowed := callScope (reversalBase base) 12 32 t
  have valid := c.fixedValid _ c.reverse_code_listed
  have dest := reversal_array ready
  have stack_align : (t.regs.get .rsp).toNat % 16 = 8 := by
    rw [ready.stack, childStack, BitVec.toNat_sub_of_le (by
      have := c.stackSpace
      change 64 ≤ (s.regs.get .rsp).toNat
      omega)]
    change ((s.regs.get .rsp).toNat - 64) % 16 = 8
    have := c.align
    have := c.stackSpace
    omega
  refine {
    cpu := t
    authority := restrict c.authority borrowed
    bits := 12
    stride := 32
    bitsPositive := by decide
    bitsFit := by decide
    strideFit := by decide
    multiple := by decide
    length := ready.length
    size := ready.stride
    arrayAligned := fun _ => by rw [ready.dest]; exact c.destinationAligned
    pc := ready.pc
    live := ready.live
    loaded := ready.code
    stackAligned := stack_align
    returnCanonical := by rw [ready.link]; exact (c.parentExecute.code 45 (by decide +kernel)).1
    codeExtent := valid
    stackExtent := reversal_stack_area ready ▸ regionSlice_valid _ _ _ c.frame_valid (by change 240 + 64 ≤ 360; decide)
    arrayExtent := dest ▸ c.tableValid
    arrayStack := ?_
    arrayCode := ?_
    stackCode := ?_
    codeAccess := ?_
    readStack := ?_
    writeScratch := ?_
    arrayAccess := ?_
    permissions := restrict_scoped _ _
    wx := fun p exec writ => c.stableWX p exec.1 writ.1
  }
  · rintro p ⟨tableHit, stackHit⟩
    have held : (frame s).Contains p := c.reversal_stack_inside ready p stackHit
    exact c.frameTable p ⟨held, dest ▸ tableHit⟩
  · rintro p ⟨tableHit, codeHit⟩
    exact c.tableFixed _ c.reverse_code_listed p ⟨dest ▸ tableHit, codeHit⟩
  · rintro p ⟨stackHit, codeHit⟩
    have held : (frame s).Contains p := c.reversal_stack_inside ready p stackHit
    exact c.frameFixed _ c.reverse_code_listed p ⟨held, codeHit⟩
  · intro p hit
    obtain ⟨i, fits, address⟩ := region_offset _ valid p hit
    subst p
    have allowed := c.reversalExecute.code i (by simpa only [Crypto.KzgBitReversal.X86_64.image_length] using fits)
    exact ⟨allowed.1, allowed.2, .inl (.inl hit)⟩
  · intro p hit
    have read := c.readable p (.inr (.inl (c.reversal_stack_inside ready p hit)))
    have borrowed : (callScope (reversalBase base) 12 32 t).protected p := by
      have fit := (reversal_stack_area ready ▸ regionSlice_valid _ _ _ c.frame_valid (by change 240 + 64 ≤ 360; decide))
      obtain ⟨j, index, address⟩ := region_offset _ fit p hit
      by_cases before : j < 56
      · exact .inr (.inr (by
          rw [address]
          apply caller_region_contains_offset
          · rw [reversal_scratch_area ready]
            exact regionSlice_valid _ _ _ c.frame_valid (by change 240 + 56 ≤ 360; decide)
          · exact before))
      · exact .inl (.inr (by
          have ownLink : (childLink s).Valid :=
            regionSlice_valid _ _ _ c.frame_valid (by change 296 + 8 ≤ 360; decide)
          have linkValid : (linkRegion t).Valid := reversal_link_area ready ▸ ownLink
          have atLink : p = (linkRegion t).base + BitVec.ofNat 64 (j - 56) := by
            rw [address]
            change t.regs.get .rsp - 56#64 + BitVec.ofNat 64 j = t.regs.get .rsp + BitVec.ofNat 64 (j - 56)
            rw [show j = (j - 56) + 56 by omega, BitVec.ofNat_add, BitVec.add_comm _ (BitVec.ofNat 64 56),
              ← BitVec.add_assoc, BitVec.sub_add_cancel]
            simp
          rw [atLink]
          exact caller_region_contains_offset _ linkValid _ (by change j < 64 at index; change j - 56 < 8; omega)))
    exact ⟨read.1, read.2, borrowed⟩
  · intro p hit
    have write := c.writable p (c.reversal_use ready p (.inr hit))
    exact ⟨write.1, write.2, .inr hit⟩
  · intro p hit
    have read := c.readable p (c.reversal_protected ready p (.inr (.inl hit)))
    have write := c.writable p (c.reversal_use ready p (.inl hit))
    exact ⟨read.1, ⟨read.2, .inr (.inl hit)⟩, ⟨write.2, .inl hit⟩⟩

end Crypto.Kzg.Domain.X86_64
