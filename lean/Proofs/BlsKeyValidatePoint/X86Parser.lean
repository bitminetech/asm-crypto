import Proofs.BlsKeyValidatePoint.X86Launch
import Proofs.BlsG1Uncompress.X86CallerAll
import Proofs.BlsG1InSubgroup.X86FieldNumeric

set_option maxRecDepth 22000
set_option maxHeartbeats 7500000

namespace Crypto.BlsKeyValidatePoint.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64 read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG1InSubgroup.X86_64 (read_word_of_frame)
open Crypto.BlsG1Uncompress.ARM64 (Literal words_of_same_cells)
open Crypto.BlsG1Uncompress.X86_64 (callerInput callerOutput callerFrame callerLink callerScope callerEncoded
  CallerResources CallerImage linkedCode linkedLiteral imageRegion completeFamily callerPoint)

theorem byteView_cells {m n : Mem} {p : Val} (same : m.read p = n.read p) :
    (byteView m).cells p = (byteView n).cells p := by
  simp only [byteView, Arm64.Memory.ofFn, same]

structure ParserStatic (adx : Bool) (base : Val) (rights : Authority) (s : Cpu) : Prop where
  image : CallerImage adx (parserBase base) s
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  link : canonical (CallSite.parser.link base) = true
  inputValid : (callerInput s).Valid
  inputRead : ∀ p, (callerInput s).Contains p → canonical p = true ∧ rights.readable p
  inputAway : (workStack s).Disjoint (callerInput s)
  codeCanonical : ∀ p, linkedCode adx (parserBase base) p → canonical p = true
  codeExec : ∀ p, linkedCode adx (parserBase base) p → rights.executable p
  codeReadonly : ∀ p, linkedCode adx (parserBase base) p → ¬ rights.writable p
  codeAway : ∀ p, (workStack s).Contains p → ¬ linkedCode adx (parserBase base) p
  literalRead : ∀ k p, (linkedLiteral adx (parserBase base) k).Contains p → canonical p = true ∧ rights.readable p
  literalAway : ∀ k, (workStack s).Disjoint (linkedLiteral adx (parserBase base) k)
  literalReadonly : ∀ k p, (linkedLiteral adx (parserBase base) k).Contains p → ¬ rights.writable p

private theorem parser_link {base : Val} {s u : Cpu} (entered : ParserEntered base s u) :
    u.mem.readSize .q (u.regs.get .rsp) = CallSite.parser.link base := by
  rw [entered.memory, entered.stack, read64_write64]

private theorem parser_image {adx base rights s u events}
    (static : ParserStatic adx base rights s)
    (path : LinkedReplay (family adx base) rights s events u) :
    CallerImage adx (parserBase base) u := by
  refine ⟨?_, static.image.codeValid, static.image.literalValid, static.image.literalAligned, ?_, ?_⟩
  · intro image j offset
    have held : (imageRegion adx (parserBase base) image).Contains _ :=
      caller_region_contains_offset _ (static.image.codeValid image) j offset
    have frame := path.keeps_unwritable _ (static.codeReadonly _ ⟨image, held⟩)
    change UInt8.ofBitVec (u.mem.read ((imageRegion adx (parserBase base) image).base + BitVec.ofNat 64 j)) = _
    rw [frame]
    exact static.image.code image j offset
  · intro k
    have same p (hit : (linkedLiteral adx (parserBase base) k).Contains p) :=
      byteView_cells (path.keeps_unwritable p (static.literalReadonly k p hit))
    have fits : 48 ≤ (linkedLiteral adx (parserBase base) k).bytes := by
      cases adx <;> cases k <;> exact of_decide_eq_true rfl
    rw [words_of_same_cells _ (static.image.literalValid k) fits same]
    exact static.image.words k
  · intro k member
    have same p (hit : (linkedLiteral adx (parserBase base) k).Contains p) :=
      byteView_cells (path.keeps_unwritable p (static.literalReadonly k p hit))
    have fits : 48 + 8 ≤ (linkedLiteral adx (parserBase base) k).bytes := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> cases adx <;> exact of_decide_eq_true rfl
    exact (read_word_of_frame (static.image.literalValid k) same 48 fits).trans (static.image.inverse k member)

theorem parser_admission {adx base rights s u events}
    (res : WrapperResources adx base rights s) (static : ParserStatic adx base rights s)
    (path : LinkedReplay (family adx base) rights s events u) (entered : ParserEntered base s u) :
    CallerResources adx (parserBase base) rights u := by
  have input : callerInput u = callerInput s := by simp [callerInput, entered.input]
  obtain ⟨_, frame, retSlot⟩ := stack_slices entered.stack
  have point : callerOutput u = slice (fullStack s) 2288 144 := by
    unfold callerOutput slice fullStack
    rw [entered.scratch]
    unfold pointSlot
    congr 1
    bv_omega
  have link : callerLink u = slice (fullStack s) 2280 8 := retSlot
  have work : workStack s = slice (fullStack s) 0 2504 := by simp [workStack, slice]
  have wrValid := writable_valid res.extent
  have frameOnWork : callerFrame u = slice (workStack s) 912 1368 := by
    rw [frame]
    unfold slice workStack
    rfl
  have pointOnWork : callerOutput u = slice (workStack s) 2288 144 := by
    rw [point]
    unfold slice workStack
    rfl
  have frameOwned p (h : (callerFrame u).Contains p) : (workStack s).Contains p :=
    slice_inside _ _ _ wrValid ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) p (frameOnWork ▸ h)
  have pointOwned p (h : (callerOutput u).Contains p) : (workStack s).Contains p :=
    slice_inside _ _ _ wrValid ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) p (pointOnWork ▸ h)
  have frameApart : (callerFrame u).Disjoint (callerOutput u) := by
    rw [frame, point]
    exact slices_disjoint _ _ _ _ _ res.extent ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide))
  have linkApart p (h : (callerScope adx (parserBase base) u).exclusive p) (linkHit : (callerLink u).Contains p) : False := by
    rw [link] at linkHit
    rcases h with h | h
    · rw [frame] at h
      exact slices_disjoint _ _ _ _ _ res.extent (by decide : 912 + 1368 ≤ 2280)
        ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) p ⟨h, linkHit⟩
    · rw [point] at h
      exact slices_disjoint _ _ _ _ _ res.extent (by decide : 2280 + 8 ≤ 2288)
        ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) p ⟨linkHit, h⟩
  have read p (seen : BlsG1Uncompress.X86_64.callerReadAt adx (parserBase base) u p) :
      canonical p = true ∧ rights.readable p := by
    rcases seen with reads | ret | ⟨k, literal⟩ | tmp
    · exact static.inputRead p (input ▸ reads)
    · exact res.read p (slice_inside _ _ _ res.extent ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) p (link ▸ ret))
    · exact static.literalRead k p literal
    · exact res.read p (slice_inside _ _ _ res.extent ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) p (frame ▸ tmp))
  have canonicalBorrow p (seen : (callerScope adx (parserBase base) u).protected p) :
      canonical p = true := by
    rcases seen with (reads | ret | insns | literal) | (tmp | pointHit)
    · exact (read p (.inl reads)).1
    · exact (read p (.inr (.inl ret))).1
    · exact static.codeCanonical p insns
    · exact (read p (.inr (.inr (.inl literal)))).1
    · exact (read p (.inr (.inr (.inr tmp)))).1
    · exact (res.write p (pointOwned p pointHit)).1
  refine ⟨parser_image static path, entered.pc, entered.live, ?_, ?_, ?_, input.symm ▸ static.inputValid,
    point.symm ▸ slice_valid _ _ _ res.extent ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)),
    link.symm ▸ slice_valid _ _ _ res.extent ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)) ( by first | decide | (change _ ≤ 2512; decide) | (change _ ≤ 2504; decide)), frameApart,
    ?_, canonicalBorrow, fun p h => (read p h).2,
    (fun p h => (res.write p (h.elim (frameOwned p) (pointOwned p))).2), static.codeExec⟩
  · rw [entered.stack, BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; have room := res.space; omega)]
    have room := res.space
    change 1368 ≤ (s.regs.get .rsp).toNat - 224
    omega
  · rw [entered.stack, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, static.aligned]
    decide
  · rw [parser_link entered]
    exact static.link
  · intro p h shared
    have held := h.elim (frameOwned p) (pointOwned p)
    rcases shared with reads | ret | insns | ⟨k, literal⟩
    · exact static.inputAway p ⟨held, input ▸ reads⟩
    · exact linkApart p h ret
    · exact static.codeAway p held insns
    · exact static.literalAway k p ⟨held, literal⟩

end Crypto.BlsKeyValidatePoint.X86_64
