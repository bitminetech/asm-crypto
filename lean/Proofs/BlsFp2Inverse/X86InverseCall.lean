import Proofs.BlsFp2Inverse.X86Invocation
import Proofs.BlsFpInverse.X86Paired

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_slice frame_base_end)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsFp2SignBit.X86_64 (childAuthority child_scoped)
open Crypto.BlsFpMul.X86_64 (Readable readLimbs)
open Crypto.BlsFp2Square.X86_64 (CanRead)

structure InverseAt {base : Val} (c : Invocation base) (entry : Cpu) : Prop where
  pc : entry.rip = inverseAt base
  live : entry.ms = none
  source : entry.regs.get .rdi = (layout c.cpu).output
  destination : entry.regs.get .rsi = (layout c.cpu).temporary
  stack : entry.regs.get .rsp = c.cpu.regs.get .rsp - 160#64
  link : entry.mem.readSize .q (entry.regs.get .rsp) = resume .invertNorm base
  canonical : Crypto.BlsFpInverse.X86_64.inputValue entry < Crypto.BlsFpNeg.modulus

structure CallContext {base : Val} (c : Invocation base) (entry : Cpu) : Prop where
  loaded : ∀ i, loaded (codeBytes i) (codeBase base i) entry
  exponent : (readLimbs entry.mem (exponentArea base).base).value = EthLib.Cryptography.Bls.Fp.modulus - 2
  one : (readLimbs entry.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  pool : Crypto.BlsFpMul.X86_64.modulusWords entry (codeBase base .multiply) = Crypto.BlsFpNeg.modulusWords
  inverse : Crypto.BlsFpMul.X86_64.constantWord entry (codeBase base .multiply) 48 =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

def inverseAuthority {base : Val} (c : Invocation base) (entry : Cpu) : Authority :=
  childAuthority c.authority (childScope (inverseAt base) entry)

theorem inverse_source {base : Val} {c : Invocation base} {entry : Cpu} (here : InverseAt c entry) :
    Crypto.BlsFpInverse.X86_64.inputArea entry = (Slot.output 0).area (layout c.cpu) := by
  change (⟨entry.regs.get .rdi, 48⟩ : Region) = ⟨(layout c.cpu).output + 0#64, 48⟩
  rw [here.source, BitVec.add_zero]

theorem inverse_destination {base : Val} {c : Invocation base} {entry : Cpu} (here : InverseAt c entry) :
    Crypto.BlsFpInverse.X86_64.outputArea entry = (Slot.temporary 0).area (layout c.cpu) := by
  change (⟨entry.regs.get .rsi, 48⟩ : Region) = ⟨(layout c.cpu).temporary + 0#64, 48⟩
  rw [here.destination, BitVec.add_zero]

theorem inverse_stack {base : Val} {c : Invocation base} {entry : Cpu} (here : InverseAt c entry) :
    Crypto.BlsFpInverse.X86_64.frame entry = regionSlice (frame c.cpu) 0 1000 := by
  unfold Crypto.BlsFpInverse.X86_64.frame frame
  rw [here.stack, stackRegion_slice _ _ _ _ (by decide)]
  change (⟨c.cpu.regs.get .rsp - 160#64 - 1000#64, 1000⟩ : Region) =
    ⟨c.cpu.regs.get .rsp - 1160#64, 1000⟩
  rw [BitVec.sub_sub]
  rfl

theorem inverse_link {base : Val} {c : Invocation base} {entry : Cpu} (here : InverseAt c entry) :
    Crypto.BlsFpInverse.X86_64.returnArea entry = nestedReturn c.cpu := by
  unfold Crypto.BlsFpInverse.X86_64.returnArea nestedReturn frame
  rw [here.stack, stackRegion_slice _ _ _ _ (by decide)]
  rfl

private theorem inverse_code_area (base : Val) (img : Crypto.BlsFpInverse.X86_64.Image) :
    Crypto.BlsFpInverse.X86_64.codeArea (inverseAt base) img = codeArea base (map_inverse_image img) := by
  unfold Crypto.BlsFpInverse.X86_64.codeArea codeArea
  rw [inverse_image_base, inverse_image_bytes]

private theorem source_in_output {base : Val} {c : Invocation base} {entry : Cpu} (here : InverseAt c entry)
    (p : Val) (hit : (Crypto.BlsFpInverse.X86_64.inputArea entry).Contains p) :
    (outputArea (layout c.cpu)).Contains p := by
  rw [inverse_source here] at hit
  exact slot_inside (valid_layout c) (.output 0) (by decide) p hit

private theorem destination_in_temp {base : Val} {c : Invocation base} {entry : Cpu} (here : InverseAt c entry)
    (p : Val) (hit : (Crypto.BlsFpInverse.X86_64.outputArea entry).Contains p) :
    (temporaryArea (layout c.cpu)).Contains p := by
  rw [inverse_destination here] at hit
  exact slot_inside (valid_layout c) (.temporary 0) (by decide) p hit

private theorem stack_in_outer {base : Val} {c : Invocation base} {entry : Cpu} (here : InverseAt c entry)
    (p : Val) (hit : (Crypto.BlsFpInverse.X86_64.frame entry).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 0 + 1000 ≤ 1160; decide) p (inverse_stack here ▸ hit)

private theorem link_in_outer {base : Val} {c : Invocation base} {entry : Cpu} (here : InverseAt c entry)
    (p : Val) (hit : (Crypto.BlsFpInverse.X86_64.returnArea entry).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1000 + 8 ≤ 1160; decide) p (inverse_link here ▸ hit)

theorem inverse_fits {base : Val} {c : Invocation base} {entry : Cpu} (here : InverseAt c entry) :
    ScopeFits (childScope (inverseAt base) entry) (scope base c.cpu) := by
  have exclusive (p : Val) (member : (childScope (inverseAt base) entry).exclusive p) :
      (scope base c.cpu).exclusive p := by
    rcases member with stack | out
    · exact .inr (stack_in_outer here p stack)
    · exact .inr (temporary_inside c p (destination_in_temp here p out))
  refine ⟨?_, exclusive⟩
  intro p owns
  rcases owns with shared | exclusiveMem
  · rcases shared with code | exp | one | pool | link | input
    · obtain ⟨img, inside⟩ := code
      exact .inl (.inl ⟨map_inverse_image img, inverse_code_area base img ▸ inside⟩)
    · exact .inl (.inr (.inl (.inl exp)))
    · exact .inl (.inr (.inl (.inr (.inl one))))
    · exact .inl (.inr (.inl (.inr (.inr pool))))
    · exact .inr (.inr (link_in_outer here p link))
    · exact .inr (.inl (source_in_output here p input.1))
  · exact .inr (exclusive p exclusiveMem)

private theorem inverse_code_rights {base : Val} (c : Invocation base) (entry : Cpu)
    (img : Crypto.BlsFpInverse.X86_64.Image) :
    CodeAuthority (Crypto.BlsFpInverse.X86_64.instructions img)
      (Crypto.BlsFpInverse.X86_64.imageBase (inverseAt base) img) (inverseAuthority c entry) := by
  rw [inverse_image_base, inverse_image_bytes]
  have original := c.codeRights (map_inverse_image img)
  refine ⟨?_, fun p h => original.separate p h.1 ∘ And.left⟩
  intro i inside
  have covers := caller_region_contains_offset _ (c.codeValid (map_inverse_image img)) i inside
  obtain ⟨valid, execute⟩ := original.code i inside
  refine ⟨valid, execute, .inl (.inl ⟨img, ?_⟩)⟩
  rw [inverse_code_area]
  exact covers

private theorem narrowed_read {base : Val} {c : Invocation base} {entry : Cpu} {area : Region}
    (valid : area.Valid) (available : CanRead area c.authority)
    (held : ∀ p, area.Contains p → (childScope (inverseAt base) entry).protected p) :
    Readable area (inverseAuthority c entry) := by
  refine ⟨valid, ?_⟩
  intro p inside
  obtain ⟨address, grant⟩ := available p inside
  exact ⟨address, grant, held p inside⟩

private theorem inverse_frame_no_output {base : Val} {c : Invocation base} {entry : Cpu}
    (here : InverseAt c entry) :
    (Crypto.BlsFpInverse.X86_64.frame entry).Disjoint (Crypto.BlsFpInverse.X86_64.outputArea entry) := by
  have apart : (regionSlice (frame c.cpu) 0 1000).Disjoint (temporaryArea (layout c.cpu)) := by
    rw [temporary_slice]
    exact regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1008 + 96 ≤ 1160; decide)
  exact fun p hit => apart p ⟨inverse_stack here ▸ hit.1, destination_in_temp here p hit.2⟩

private theorem inverse_source_apart {base : Val} {c : Invocation base} {entry : Cpu}
    (here : InverseAt c entry) :
    (Crypto.BlsFpInverse.X86_64.outputArea entry).Disjoint (Crypto.BlsFpInverse.X86_64.inputArea entry) :=
  fun p hit => c.outputStack p ⟨source_in_output here p hit.2,
    temporary_inside c p (destination_in_temp here p hit.1)⟩

noncomputable def inverseInvocation {base : Val} (c : Invocation base) (entry : Cpu)
    (here : InverseAt c entry) (context : CallContext c entry) : InverseInvocation (inverseAt base) := by
  have frames : (Crypto.BlsFpInverse.X86_64.frame entry).Valid := by
    rw [inverse_stack here]
    exact regionSlice_valid _ _ _ (frame_valid c) (by change 0 + 1000 ≤ 1160; decide)
  have destination : (Crypto.BlsFpInverse.X86_64.outputArea entry).Valid := by
    rw [inverse_destination here]
    exact slot_valid (valid_layout c) _ (by decide)
  have fitted := inverse_fits here
  have spBefore := frame_base_end (c.cpu.regs.get .rsp) 160 (by
    have h := c.stackAvailable; change 1160 ≤ _ at h; omega)
  have tempBefore := frame_base_end (c.cpu.regs.get .rsp) 152 (by
    have h := c.stackAvailable; change 1160 ≤ _ at h; omega)
  refine {
    cpu := entry
    authority := inverseAuthority c entry
    pc := here.pc
    active := here.live
    loaded := ?_
    codeRights := inverse_code_rights c entry
    codeValid := fun i => (inverse_code_area base i).symm ▸ c.codeValid (map_inverse_image i)
    canonicalPower := c.canonicalInversePower
    canonicalMultiply := ?_
    canonicalAfterPow := c.canonicalPowerReturn
    canonicalReturn := here.link.symm ▸ c.canonicalResume .invertNorm
    stackAvailable := ?_
    stackAligned := ?_
    input := ?_
    returnSlot := ?_
    literal := ?_
    montgomeryOne := ?_
    constants := ?_
    stackRead := ?_
    stackWrite := ?_
    outputValid := destination
    outputWrite := ?_
    disjoint := inverse_source_apart here
    stackInput := fun p h => c.outputStack p ⟨source_in_output here p h.2, stack_in_outer here p h.1⟩
    stackOutput := inverse_frame_no_output here
    exclusiveShared := ?_
    inputAligned := ?_
    outputAligned := ?_
    exponentAligned := c.exponentAligned
    poolAligned := c.poolAligned
    inputReduced := here.canonical
    exponentMatch := context.exponent
    oneMatch := context.one
    poolMatch := ?_
    inverseMatch := ?_
    permissions := child_scoped _ _ }
  · intro i; rw [inverse_image_base, inverse_image_bytes]; exact context.loaded _
  · rw [nested_product_address]
    exact c.canonicalCallee .squareReal
  · rw [here.stack]
    have h := c.stackAvailable
    change 1160 ≤ _ at h
    change (c.cpu.regs.get .rsp - 160#64).toNat + 160 = _ at spBefore
    omega
  · rw [here.stack]
    change (c.cpu.regs.get .rsp - 160#64).toNat + 160 = _ at spBefore
    have h := c.stackAligned
    omega
  · have valid : (Crypto.BlsFpInverse.X86_64.inputArea entry).Valid := by
      rw [inverse_source here]; exact slot_valid (valid_layout c) _ (by decide)
    exact narrowed_read valid (fun p hit => c.readOutput p (source_in_output here p hit))
      (fun p hit => .inl (.inr (.inr (.inr (.inr (.inr
        ⟨hit, fun h => inverse_source_apart here p ⟨h, hit⟩⟩))))))
  · have valid : (Crypto.BlsFpInverse.X86_64.returnArea entry).Valid := by
      rw [inverse_link here]
      exact regionSlice_valid _ _ _ (frame_valid c) (by change 1000 + 8 ≤ 1160; decide)
    exact narrowed_read valid (fun p h => c.readStack p (link_in_outer here p h))
      (fun p h => .inl (.inr (.inr (.inr (.inr (.inl h))))))
  · exact narrowed_read c.readExponent.extent c.readExponent.read (fun p h => .inl (.inr (.inl h)))
  · exact narrowed_read c.readOne.extent c.readOne.read (fun p h => .inl (.inr (.inr (.inl h))))
  · exact narrowed_read c.readPool.extent c.readPool.read (fun p h => .inl (.inr (.inr (.inr (.inl h)))))
  · intro p h
    obtain ⟨canon, readable⟩ := c.readStack p (stack_in_outer here p h)
    exact ⟨canon, readable, .inr (.inl h)⟩
  · intro p h
    obtain ⟨canon, writable⟩ := c.writeStack p (stack_in_outer here p h)
    exact ⟨canon, writable, .inl h⟩
  · intro p h
    obtain ⟨canon, writable⟩ := c.writeStack p (temporary_inside c p (destination_in_temp here p h))
    exact ⟨canon, writable, .inr h⟩
  · intro p owned overlap
    have outer := fitted.writes p owned
    rcases overlap with code | exp | one | pool | link
    · obtain ⟨img, inside⟩ := code
      exact c.noCodeWrite p outer ⟨map_inverse_image img, inverse_code_area base img ▸ inside⟩
    · exact c.noConstantsWrite p outer (.inl exp)
    · exact c.noConstantsWrite p outer (.inr (.inl one))
    · exact c.noConstantsWrite p outer (.inr (.inr pool))
    · have atLink : (nestedReturn c.cpu).Contains p := inverse_link here ▸ link
      rcases owned with stack | result
      · exact regionSlices_disjoint _ 0 1000 1000 8 (frame_valid c) (by decide)
          (by change 1008 ≤ 1160; decide) p ⟨inverse_stack here ▸ stack, atLink⟩
      · exact regionSlices_disjoint _ 1000 8 1008 96 (frame_valid c) (by decide)
          (by change 1104 ≤ 1160; decide) p ⟨atLink, temporary_slice c.cpu ▸ destination_in_temp here p result⟩
  · change (entry.regs.get .rdi).toNat % 8 = 0
    rw [here.source]
    exact c.outputAligned
  · change (entry.regs.get .rsi).toNat % 8 = 0
    rw [here.destination]
    change (c.cpu.regs.get .rsp - 152#64).toNat % 8 = 0
    have alignment := c.stackAligned
    change (c.cpu.regs.get .rsp - 152#64).toNat + 152 = _ at tempBefore
    omega
  · rw [nested_product_address]
    exact context.pool
  · rw [nested_product_address]
    exact context.inverse

end Crypto.BlsFp2Inverse.X86_64
