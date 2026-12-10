import Proofs.BlsG1Uncompress.X86CallerNegateEntry

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Conjugate (copiedRegion copied_outside copyWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords ethlibReference Words)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg.X86_64.Standard (fullCode)
open Crypto.BlsFpNeg.X86_64.Standard.ActualRules (EntryPublic)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open EthLib.Base.ByteOrder (toLE)

def negatedRoot (n : Nat) := ethlibReference (toLE 48 n)

private theorem negate_regions {fast : Bool} {base : Val} {o s e : Cpu}
    (stack : s.regs.get .rsp = o.regs.get .rsp - 264#64) (edge : NegateEdge fast base s e) :
    Region.mk (e.regs.get .rdi) 48 = regionSlice (callerFrame o) 1248 48 ∧
    Region.mk (e.regs.get .rsi) 48 = regionSlice (callerFrame o) 1152 48 ∧
    Region.mk (e.regs.get .rsp) 8 = regionSlice (callerFrame o) 1096 8 := by
  refine ⟨by rw [edge.src]; exact caller_stack_window stack 144 48,
    by rw [edge.dst]; exact caller_stack_window stack 48 48, ?_⟩
  rw [edge.stack, stack, regionSlice]
  congr 1
  change o.regs.get .rsp - 264#64 - 8#64 = o.regs.get .rsp - 1368#64 + 1096#64
  bv_omega

private theorem copied_negation_words (m : Arm64.Memory) (dst src : Val) :
    Crypto.BlsFpNeg.ARM64.readWords (copyWords m dst src 6) dst =
      Crypto.BlsFpNeg.ARM64.readWords m src := by
  have h (i : Fin 6) :=
    Crypto.BlsFp12Conjugate.copied_word m dst src
      6 i.val i.isLt (by decide)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  unfold Crypto.BlsFpNeg.ARM64.readWords
  rw [Words.mk.injEq]
  exact ⟨by change _ = _ at h0; have zero : BitVec.ofNat 64 (8 * (0 : Fin 6).val) = 0#64 := rfl; rwa [zero, BitVec.add_zero, BitVec.add_zero] at h0, h1, h2, h3, h4, h5⟩

private theorem negated_input {fast : Bool} {base : Val} {rights : Authority} {o s e : Cpu} {n : Nat}
    (res : CallerResources fast base rights o) (prior : CallerSelectedRoot base false o s n)
    (copy : NegateCopied s (execute negateCopy s)) (edge : NegateEdge fast base s e) :
    memoryWords e (e.regs.get .rdi) = readLimbs s.mem (s.regs.get .rsp + 48#64) := by
  have valid := caller_frame_valid res
  obtain ⟨src, _, link⟩ := negate_regions prior.stack edge
  have preserve : readLimbs e.mem (e.regs.get .rdi) = readLimbs (execute negateCopy s).mem (e.regs.get .rdi) := by
    apply limbs_agree
    · rw [src]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
    · intro p held
      rw [edge.memory]
      apply write_link_frame
      · rw [← edge.stack, link]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
      · rw [← edge.stack, link]
        rw [src] at held
        exact fun h => regionSlices_disjoint _ 1096 8 1248 48 valid
          (by decide) (by change _ ≤ 1368; decide) _ ⟨h, held⟩
  change readLimbs e.mem (e.regs.get .rdi) = _
  rw [preserve]
  rw [native_limbs (execute negateCopy s).mem, native_limbs s.mem, copy.memory, edge.src]
  exact copied_negation_words _ _ _

private theorem negate_invocation {fast : Bool} {base : Val} {rights : Authority}
    {o s e : Cpu} {n : Nat} {events} (res : CallerResources fast base rights o)
    (prior : CallerSelectedRoot base false o s n) (edge : NegateEdge fast base s e)
    (path : LinkedReplay (completeFamily fast base) (callerAuthority fast base o rights) o events e)
    (good : (memoryWords e (e.regs.get .rdi)).value < modulus) :
    NegateEntry fast base (callerAuthority fast base o rights) e := by
  obtain ⟨src, dst, link⟩ := negate_regions prior.stack edge
  have valid := caller_frame_valid res
  have held (p : Val) (off len j : Nat) (fits : off + len ≤ 1368) (within : j < len)
      (region : Region.mk p len = regionSlice (callerFrame o) off len) :
      (regionSlice (callerFrame o) off len).Contains (p + BitVec.ofNat 64 j) := by
    have ext : (Region.mk p len).Valid := by
      rw [region]
      exact regionSlice_valid _ _ _ valid fits
    rw [← region]
    exact caller_region_contains_offset _ ext j within
  refine ⟨edge.pc, caller_image_kept res path (negateImage fast), edge.live, ?_,
    caller_code_readonly res, ?_, good, ?_, ?_⟩
  · constructor
    · intro j fits
      obtain ⟨can, executable⟩ := (caller_code_authority res (negateImage fast)).code j fits
      exact ⟨can, executable⟩
    · intro j fits
      exact caller_frame_slice_read res 1248 48 (by decide) _ (held _ 1248 48 j (by decide) fits src)
    · intro j fits
      apply caller_literal_read res .negModulus
      exact caller_region_contains_offset _ (res.image.literalValid .negModulus) j fits
    · intro j fits
      exact caller_write res _ (caller_slice res 1152 48 (by decide) _ (held _ 1152 48 j (by decide) fits dst))
    · intro j fits
      exact caller_frame_slice_read res 1096 8 (by decide) _ (held _ 1096 8 j (by decide) fits link)
  · change readLimbs e.mem (e.rip + _) = _
    rw [edge.pc, native_limbs]
    exact (caller_literal_words res path .negModulus (by change 48 ≤ 48; decide)).trans rfl
  · rw [edge.stack, edge.memory, Crypto.X86_64.read64_write64]
    exact caller_wrapper_target res 0x295 (by cases fast <;> decide +kernel)
  · intro j
    have has := held _ 1096 8 j.val (by decide) j.isLt link
    have area : (Region.mk (e.regs.get .rsi) 48).Valid := by
      rw [dst]
      exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
    apply caller_outside_delta _ area
    rw [dst]
    exact fun h => regionSlices_disjoint _ 1096 8 1152 48 valid
      (by decide) (by change _ ≤ 1368; decide) _ ⟨has, h⟩

theorem caller_negate_root_paired {fast : Bool} {base : Val} {ra rb : Authority}
    {a b s t : Cpu} {n : Nat} {events}
    (left : CallerResources fast base ra a) (right : CallerResources fast base rb b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp)
    (pa : LinkedReplay (completeFamily fast base) (callerAuthority fast base a ra) a events s)
    (pb : LinkedReplay (completeFamily fast base) (callerAuthority fast base b rb) b events t)
    (fa : CallerSelectedRoot base false a s n) (fb : CallerSelectedRoot base false b t n) (bound : n < modulus) :
    ∃ x y es, LinkedReplay (completeFamily fast base) (callerAuthority fast base a ra) a es x ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rb) b es y ∧
      CallerSelectedRoot base true a x (negatedRoot n) ∧ CallerSelectedRoot base true b y (negatedRoot n) ∧ es.length ≤ events.length + 10100 := by
  obtain ⟨_, ca, cb, coa, cob, ea, eb, setupCount⟩ := caller_negate_entry_paired left right stackEq pa pb fa fb
  have ia := negated_input left fa coa ea
  have ib := negated_input right fb cob eb
  have ga := negate_invocation left fa ea ca (by rw [ia, fa.y]; exact bound)
  have gb := negate_invocation right fb eb cb (by rw [ib, fb.y]; exact bound)
  have same : s.regs.get .rsp = t.regs.get .rsp := by rw [fa.stack, fb.stack, stackEq]
  have pu : EntryPublic (negateEntered fast s) (negateEntered fast t) :=
    ⟨ea.pc.trans eb.pc.symm, by rw [ea.src, eb.src, same], by rw [ea.dst, eb.dst, same],
      by rw [ea.stack, eb.stack, same]⟩
  obtain ⟨_, na, nb, xa, xb, negCount⟩ := paired_negate_child ga gb pu
  have result {o u e out : Cpu} {rights : Authority}
      (res : CallerResources fast base rights o) (f : CallerSelectedRoot base false o u n)
      (co : NegateCopied u (execute negateCopy u)) (edge : NegateEdge fast base u e)
      (input : memoryWords e (e.regs.get .rdi) = readLimbs u.mem (u.regs.get .rsp + 48#64))
      (r : NegateResult e out) : CallerSelectedRoot base true o out (negatedRoot n) := by
    obtain ⟨_, dst, link⟩ := negate_regions f.stack edge
    have valid := caller_frame_valid res
    have copyZone : copiedRegion (maskedArea u) 6 = regionSlice (callerFrame o) 1248 48 :=
      caller_stack_window f.stack 144 48
    have w : (Region.mk (e.regs.get .rsi) 48).Valid := by
      rw [dst]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
    have v : (copiedRegion (maskedArea u) 6).Valid := by
      rw [copyZone]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
    have keep (p : Val) (ho : ¬(regionSlice (callerFrame o) 1152 48).Contains p)
        (hc : ¬(regionSlice (callerFrame o) 1248 48).Contains p)
        (hl : ¬(regionSlice (callerFrame o) 1096 8).Contains p) :
        out.mem.read p = u.mem.read p := by
      calc
        out.mem.read p = e.mem.read p := by
          rw [← byteView_read, ← byteView_read, r.memory]
          unfold Crypto.BlsFpNeg.ARM64.writeWords Arm64.Memory.read8
          rw [writeWords_outside _ _ _ 6 _ (caller_outside_delta _ w p (by rwa [dst]))]
        _ = (execute negateCopy u).mem.read p := by
          rw [edge.memory]
          apply write_link_frame
          · rw [← edge.stack, link]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
          · rwa [← edge.stack, link]
        _ = u.mem.read p := by
          rw [← byteView_read, ← byteView_read, co.memory]
          unfold Arm64.Memory.read8
          rw [copied_outside _ _ _ _ v p (by rwa [copyZone])]
    have sp : out.regs.get .rsp = u.regs.get .rsp := by rw [r.stack, edge.stack]; bv_omega
    have xRegion : Region.mk (u.regs.get .rsp) 48 = regionSlice (callerFrame o) 1104 48 := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using caller_stack_window f.stack 0 48
    refine ⟨?_, sp.trans f.stack, r.live, ?_, ?_, ?_⟩
    · rw [r.pc, edge.stack, edge.memory, Crypto.X86_64.read64_write64]; rfl
    · exact f.checkpoint.advance ((r.saved 1).trans edge.output) ((r.saved 2).trans edge.header)
        (fun p safe => keep p
          (fun h => safe (caller_local_slice res 1152 48 (by decide) p h))
          (fun h => safe (caller_local_slice res 1248 48 (by decide) p h))
          (fun h => safe (caller_local_slice res 1096 8 (by decide) p h)))
    · rw [sp, ← f.x]
      apply congrArg Words.value
      apply limbs_agree
      · rw [xRegion]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
      · intro p hx
        rw [xRegion] at hx
        exact keep p
          (fun h => regionSlices_disjoint _ 1104 48 1152 48 valid (by decide) (by change _ ≤ 1368; decide) p ⟨hx, h⟩)
          (fun h => regionSlices_disjoint _ 1104 48 1248 48 valid (by decide) (by change _ ≤ 1368; decide) p ⟨hx, h⟩)
          (fun h => regionSlices_disjoint _ 1096 8 1104 48 valid (by decide) (by change _ ≤ 1368; decide) p ⟨h, hx⟩)
    · rw [sp, ← edge.dst, product_output _ _ _ _ r.memory, r.reference, input]
      have eq := congrArg (toLE 48) f.y
      rw [← Crypto.BlsFpNeg.ofLE_words, EthLib.Base.ByteOrder.toLE_ofLE] at eq
      rw [eq]; rfl
  exact ⟨_, _, _, ca.append (((na.sumRight _).sumRight _).sumRight _),
    cb.append (((nb.sumRight _).sumRight _).sumRight _), result left fa coa ea ia xa, result right fb cob eb ib xb, by simp only [List.length_append]; omega⟩

end Crypto.BlsG1Uncompress.X86_64

