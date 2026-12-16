import Proofs.KzgExtendedCells.X86Turn
set_option autoImplicit false
set_option maxRecDepth 25000

namespace Crypto.Kzg.ExtendedCells.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (restrict restrict_scoped)
open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.X86_64 (codeRegion stackRegion scratchRegion linkRegion callScope inputRegion)

structure ReversalReady (profile : Profile) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = reversalBase profile base
  live : t.ms = none
  stack : t.regs.get .rsp = childStack s
  dest : t.regs.get .rdi = s.regs.get .rsi
  length : t.regs.get .rsi = (orderRegion profile base).base
  order : t.mem.readSize .q (t.regs.get .rsi) = 8192#64
  stride : t.regs.get .rdx = (strideRegion profile base).base
  width : t.mem.readSize .q (t.regs.get .rdx) = 32#64
  link : t.mem.readSize .q (t.regs.get .rsp) = base + 117#64
  code : Crypto.Poly1305.X86_64.loaded Crypto.KzgBitReversal.x86Instructions (reversalBase profile base) t

theorem ReversalReady.order_region {profile : Profile} {base : Val} {s t : Cpu}
    (ready : ReversalReady profile base s t) :
    inputRegion (t.regs.get .rsi) = orderRegion profile base := by
  rw [ready.length]
  rfl

theorem ReversalReady.stride_region {profile : Profile} {base : Val} {s t : Cpu}
    (ready : ReversalReady profile base s t) :
    inputRegion (t.regs.get .rdx) = strideRegion profile base := by
  rw [ready.stride]
  rfl

theorem reversal_stack_area {profile : Profile} {base : Val} {s t : Cpu} (ready : ReversalReady profile base s t) :
    stackRegion t = regionSlice (frame s) 272 64 := by
  unfold stackRegion
  rw [ready.stack, childStack, BitVec.sub_sub]
  change (⟨s.regs.get .rsp - 120#64, 64⟩ : Region) = regionSlice (Crypto.HMACSHA256.stackRegion (s.regs.get .rsp) 392) 272 64
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]

theorem reversal_scratch_area {profile : Profile} {base : Val} {s t : Cpu} (ready : ReversalReady profile base s t) :
    scratchRegion t = regionSlice (frame s) 272 56 := by
  unfold scratchRegion
  rw [reversal_stack_area ready]
  rfl

private theorem reversal_link_area {profile : Profile} {base : Val} {s t : Cpu} (ready : ReversalReady profile base s t) :
    linkRegion t = childLink s := by
  unfold linkRegion
  rw [ready.stack]
  have eq := child_link_base s
  change (⟨childStack s, 8⟩ : Region) = ⟨(childLink s).base, 8⟩
  rw [eq]

theorem reversal_array {profile : Profile} {base : Val} {s t : Cpu} (ready : ReversalReady profile base s t) :
    arena (t.regs.get .rdi) 13 32 = poly s := by
  rw [ready.dest]
  rfl

theorem Invocation.reversal_stack_inside {profile : Profile} {base : Val} {s t : Cpu} (c : Invocation profile base s)
    (ready : ReversalReady profile base s t) : ∀ p, (stackRegion t).Contains p → (frame s).Contains p := by
  rw [reversal_stack_area ready]
  exact regionSlice_inside _ _ _ c.frame_valid (by change 272 + 64 ≤ 392; decide)

theorem Invocation.reversal_use {profile : Profile} {base : Val} {s t : Cpu} (c : Invocation profile base s)
    (ready : ReversalReady profile base s t) :
    ∀ p, (callScope (reversalBase profile base) 13 32 t).exclusive p → (scope profile base s).exclusive p := by
  intro p h
  rcases h with out | scratch
  · exact .inr (.inr (.inl (reversal_array ready ▸ out)))
  · rw [reversal_scratch_area ready] at scratch
    exact .inl (regionSlice_inside _ _ _ c.frame_valid (by change 272 + 56 ≤ 392; decide) p scratch)

private theorem Invocation.reverse_code_listed {profile : Profile} {base : Val} {s : Cpu} (_ : Invocation profile base s) :
    Crypto.KzgBitReversal.X86_64.codeRegion (reversalBase profile base) ∈ fixedRegions profile base s :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem rev_order_listed (profile : Profile) (base : Val) (s : Cpu) :
    orderRegion profile base ∈ fixedRegions profile base s :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem rev_stride_listed (profile : Profile) (base : Val) (s : Cpu) :
    strideRegion profile base ∈ fixedRegions profile base s :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem Invocation.reversal_protected {profile : Profile} {base : Val} {s t : Cpu} (c : Invocation profile base s)
    (ready : ReversalReady profile base s t) :
    ∀ p, (callScope (reversalBase profile base) 13 32 t).protected p → (scope profile base s).protected p := by
  rintro p ((code | link | count | width) | exclusive)
  · exact .inl ⟨_, c.reverse_code_listed, code⟩
  · exact .inr (.inl (c.link_in_frame p (reversal_link_area ready ▸ link)))
  · exact .inl ⟨_, rev_order_listed profile base s, ready.order_region ▸ count⟩
  · exact .inl ⟨_, rev_stride_listed profile base s, ready.stride_region ▸ width⟩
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

set_option maxHeartbeats 3920000 in
noncomputable def Invocation.native_reversal {profile : Profile} {base : Val} {s t : Cpu} (c : Invocation profile base s) (ready : ReversalReady profile base s t) :
    Crypto.KzgBitReversal.X86_64.Invocation (reversalBase profile base) := by
  let borrowed := callScope (reversalBase profile base) 13 32 t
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
    authority := c.authority
    bits := 13
    stride := 32
    bitsPositive := by decide
    bitsFit := by decide
    strideFit := by decide
    multiple := by decide
    length := ready.order
    size := ready.width
    arrayAligned := fun _ => by rw [ready.dest]; exact c.polyAligned
    pc := ready.pc
    live := ready.live
    loaded := ready.code
    stackAligned := stack_align
    returnCanonical := by rw [ready.link]; exact (c.parentExecute.code 117 (by cases profile <;> decide +kernel)).1
    codeExtent := valid
    stackExtent := reversal_stack_area ready ▸ regionSlice_valid _ _ _ c.frame_valid (by change 272 + 64 ≤ 392; decide)
    arrayExtent := dest ▸ c.polyValid
    arrayStack := ?_
    arrayCode := ?_
    stackCode := ?_
    codeAccess := ?_
    readStack := ?_
    writeScratch := ?_
    arrayAccess := ?_
    inputsValid := ?_
    inputsAligned := ?_
    inputsRead := ?_
    inputsArray := ?_
    inputsStack := ?_
  }
  · rintro p ⟨tableHit, stackHit⟩
    have held : (frame s).Contains p := c.reversal_stack_inside ready p stackHit
    exact c.stackPoly p ⟨held, dest ▸ tableHit⟩
  · rintro p ⟨tableHit, codeHit⟩
    exact c.polyFixed _ c.reverse_code_listed p ⟨dest ▸ tableHit, codeHit⟩
  · rintro p ⟨stackHit, codeHit⟩
    have held : (frame s).Contains p := c.reversal_stack_inside ready p stackHit
    exact c.frameFixed _ c.reverse_code_listed p ⟨held, codeHit⟩
  · intro p hit
    obtain ⟨i, fits, address⟩ := region_offset _ valid p hit
    subst p
    have allowed := c.reversalExecute.code i (by simpa only [Crypto.KzgBitReversal.X86_64.image_length] using fits)
    exact allowed
  · intro p hit
    exact c.readable p (.inr (.inl (c.reversal_stack_inside ready p hit)))
  · intro p hit
    exact c.writable p (c.reversal_use ready p (.inr hit))
  · intro p hit
    have read := c.readable p (c.reversal_protected ready p (.inr (.inl hit)))
    have write := c.writable p (c.reversal_use ready p (.inl hit))
    exact ⟨read.1, read.2, write.2⟩
  · intro r selected
    simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
    rcases selected with rfl | rfl
    · rw [ready.length]; exact c.fixedValid _ (rev_order_listed profile base s)
    · rw [ready.stride]; exact c.fixedValid _ (rev_stride_listed profile base s)
  · intro r selected
    simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
    rcases selected with rfl | rfl
    · exact ready.length.symm ▸ c.orderAligned
    · exact ready.stride.symm ▸ c.strideAligned
  · intro r selected p hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
    rcases selected with rfl | rfl
    · exact c.readable p (.inl ⟨_, rev_order_listed profile base s, ready.order_region ▸ hit⟩)
    · exact c.readable p (.inl ⟨_, rev_stride_listed profile base s, ready.stride_region ▸ hit⟩)
  · intro r selected
    simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
    rw [dest]
    rcases selected with rfl | rfl
    · rw [ready.length]; exact c.polyFixed _ (rev_order_listed profile base s)
    · rw [ready.stride]; exact c.polyFixed _ (rev_stride_listed profile base s)
  · intro r selected p ⟨stackHit, inputHit⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
    have held := c.reversal_stack_inside ready p stackHit
    rcases selected with rfl | rfl
    · exact c.frameFixed _ (rev_order_listed profile base s) p ⟨held, ready.order_region ▸ inputHit⟩
    · exact c.frameFixed _ (rev_stride_listed profile base s) p ⟨held, ready.stride_region ▸ inputHit⟩

open Crypto.X86_64 (byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)
theorem Turn.ready {profile : Profile} {base : Val} {s u : Cpu} (c : Invocation profile base s)
    (h : Turn profile base s u) : ReversalReady profile base s u := by
  have const (r : Region) (listed : r ∈ fixedRegions profile base s) (bytes : r.bytes = 8) :
      u.mem.readSize .q r.base = s.mem.readSize .q r.base := by
    rw [byteView_read64,byteView_read64]
    apply read64_eq_of_cells
    intro j
    exact same_cell_of_read (h.stable.fixed _ listed _ (caller_region_contains_offset _
      (c.fixedValid _ listed) j.val (by rw [bytes];exact j.isLt)))
  refine ⟨h.pc,h.stable.live,h.stack,h.dest,h.order,?_,h.stride,?_,h.link,?_⟩
  · rw [h.order]
    exact (const _ (rev_order_listed profile base s) rfl).trans c.reverseOrder
  · rw [h.stride]
    exact (const _ (rev_stride_listed profile base s) rfl).trans c.reverseStride
  · intro j fit
    have l := c.reverse_code_listed
    exact (congrArg UInt8.ofBitVec (h.stable.fixed _ l _
      (caller_region_contains_offset _ (c.fixedValid _ l) j fit))).trans (c.reversalCode j fit)

end Crypto.Kzg.ExtendedCells.X86_64
