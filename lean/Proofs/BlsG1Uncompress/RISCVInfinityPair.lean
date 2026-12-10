import Proofs.BlsG1Uncompress.RISCVInfinityAccess

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem infinity_pair_result {base : Addr} {s : CPU} (h : CallerMemory s) (image : CallerImage base s)
    (writable : OutputWritable s)
    (head : s.mem.read8 (s.reg 10#5) = 0xc0#8)
    (tail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes (callerBytes s)) 1 = true)
    (pc : (infinityAfterTail (entryLoaded s)).pc = base + 0x7c#64) :
    SerialResult s (infinityReturned (infinityAfterTail (entryLoaded s))) := by
  let u := infinityAfterTail (entryLoaded s)
  have origin : u.reg 18#5 = s.reg 11#5 :=
    (infinity_after_tail_registers (entryLoaded s)).2.trans (entry_facts s).output
  have literal : (readWords u.mem (base + BitVec.ofNat 64 riscvOneDelta)).bytes =
      EthLib.Base.ByteOrder.toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus) := by
    change (readWords u.mem (linkedLiteral base .one).base).bytes = _
    rw [infinity_tail_cursor.2]
    have words : readWords (execute capture s).mem (linkedLiteral base .one).base =
        readWords s.mem (linkedLiteral base .one).base := by
      apply Crypto.BlsFp12Conjugate.words_agree _ _ (image.validLiteral .one)
      intro p contains
      apply capture_preserves_outside s p (saved_region_valid h)
      intro hit
      apply image.separated _ (Or.inl (saved_in_caller_stack h _ hit))
      exact Or.inr (Or.inr ⟨.one, contains⟩)
    rw [words, image.words]
    decide +kernel
  have ref := infinity_return_matches_reference base (callerBytes s) u pc
    (by rw [caller_header, head]; rfl) tail literal (image.validLiteral .one)
  have coordinates : Crypto.BlsG1Uncompress.reference (callerBytes s) =
      some (readPoint (infinityReturned u).mem (s.reg 11#5)) := by
    have values := ref
      (by rw [origin]; simpa only [outputField, BitVec.add_zero] using output_field_valid h 0 (by decide))
      (by rw [origin]; exact output_field_valid h 48 (by decide))
      (by rw [origin]; exact output_field_valid h 96 (by decide))
      (by rw [origin]; simpa only [outputField, BitVec.add_zero] using output_field_separate h image 0 (by decide))
      (by rw [origin]; exact output_field_separate h image 48 (by decide))
      (by rw [origin]; intro p inSource inX
          apply output_field_separate h image 0 (by decide) p
          exact ⟨by simpa only [outputField, BitVec.add_zero] using inX, inSource⟩)
      (by rw [origin]; intro p inX inY
          apply output_fields_disjoint h 0 48 (by decide) (by decide) p
          exact ⟨by simpa only [outputField, BitVec.add_zero] using inX, inY⟩)
      (by rw [origin]; intro p inX inZ
          apply output_fields_disjoint h 0 96 (by decide) (by decide) p
          exact ⟨by simpa only [outputField, BitVec.add_zero] using inX, inZ⟩)
      (by rw [origin]; intro p inY inZ; exact output_fields_disjoint h 48 96 (by decide) (by decide) p ⟨inY, inZ⟩)
    rw [origin] at values
    exact values.1
  exact result_accept coordinates (infinity_return_memory u).2 (caller_infinity_permissions h image writable pc).2

attribute [local irreducible] execute infinityAfterTail entryLoaded in
theorem infinity_serial_abi {base : Addr} {s : CPU} (h : CallerMemory s) (image : CallerImage base s)
    (writable : OutputWritable s) (pc : (infinityAfterTail (entryLoaded s)).pc = base + 0x7c#64) :
    SerialABI s (infinityReturned (infinityAfterTail (entryLoaded s))) := by
  let u := infinityAfterTail (entryLoaded s)
  have valid := caller_infinity_permissions h image writable pc
  have first := one_store_exit .infinityX base u pc valid.1.x.sourceValid valid.1.x.destValid valid.1.x.separate
  have second := one_store_exit .infinityY base (infinityXState u) first.1
    valid.1.y.sourceValid valid.1.y.destValid valid.1.y.separate
  have final := zero_store_exit base (infinityYState u) second.1
  have output : u.reg 18#5 = s.reg 11#5 :=
    (infinity_after_tail_registers (entryLoaded s)).2.trans (entry_facts s).output
  have yOutput : (infinityXState u).reg 18#5 = s.reg 11#5 := first.2.2.trans output
  have zOutput : (infinityYState u).reg 18#5 = s.reg 11#5 := second.2.2.trans yOutput
  have sp : (infinityJumped u).reg 2#5 = s.reg 2#5 - 320#64 :=
    (infinity_jump_stack (infinityZState u)).trans (final.2.trans (second.2.1.trans
      (first.2.1.trans (infinity_tail_cursor (s := s)).1)))
  have slots : RestoredSlots (s.reg 2#5 - 320#64) (infinityReturned u) := restored_slots true (infinityJumped u) sp
  apply serial_abi_of_slots (s := s) (out := infinityReturned u) h slots
  intro p saved
  have outside (off : Nat) (lim : off + 48 ≤ 144) : ¬(outputField s off).Contains p :=
    fun hit => h.stackOutput p ⟨saved_in_caller_stack h p saved, output_field_subset h off lim p hit⟩
  have awayX : ¬(Crypto.BlsFp12Conjugate.copiedRegion (OneSite.infinityX.destination u) 6).Contains p := by
    change ¬(Crypto.Baseline.Region.mk (u.reg 18#5) 48).Contains p
    rw [output]
    simpa only [outputField, BitVec.add_zero] using outside 0 (by decide)
  have awayY : ¬(Crypto.BlsFp12Conjugate.copiedRegion (OneSite.infinityY.destination (infinityXState u)) 6).Contains p := by
    change ¬(Crypto.Baseline.Region.mk ((infinityXState u).reg 18#5 + 48#64) 48).Contains p
    rw [yOutput]
    exact outside 48 (by decide)
  have awayZ : ¬(Crypto.BlsFp12Conjugate.copiedRegion ((infinityYState u).reg 18#5 + 96#64) 6).Contains p := by
    rw [zOutput]
    exact outside 96 (by decide)
  have vZ : (Crypto.BlsFp12Conjugate.copiedRegion ((infinityYState u).reg 18#5 + 96#64) 6).Valid := by
    rw [zOutput]
    exact output_field_valid h 96 (by decide)
  have firstCell : (infinityXState u).mem.cells p = u.mem.cells p := by
    simpa only [infinityXState, storeOneState] using stored_one_outside .infinityX base u pc valid.1.x.sourceValid valid.1.x.destValid valid.1.x.separate p awayX
  have secondCell : (infinityYState u).mem.cells p = (infinityXState u).mem.cells p := by
    simpa only [infinityYState, storeOneState] using stored_one_outside .infinityY base (infinityXState u) first.1 valid.1.y.sourceValid valid.1.y.destValid valid.1.y.separate p awayY
  have thirdCell : (infinityZState u).mem.cells p = (infinityYState u).mem.cells p := by
    simpa only [infinityZState] using zero_output_outside (infinityYState u) p vZ awayZ
  exact (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) (infinity_return_memory u).1).trans
    (thirdCell.trans (secondCell.trans (firstCell.trans
      (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) (infinity_tail_cursor (s := s)).2))))

theorem SerialResult.view_origin {base : Addr} {s out : CPU} (h : SerialResult (proofView base s) out) :
    SerialResult s out := by
  have input := caller_bytes_view base s
  exact ⟨h.status.trans (congrArg Crypto.BlsG1Uncompress.status input), h.stack,
    fun point hit => h.coordinates point ((congrArg Crypto.BlsG1Uncompress.reference input).trans hit)⟩

theorem infinity_paired {base : Addr} {s t : CPU} (pcS : s.pc = base) (pcT : t.pc = base)
    (same : SamePublic s t) (memoryS : CallerMemory s) (memoryT : CallerMemory t)
    (imageS : CallerImage base s) (imageT : CallerImage base t)
    (writableS : OutputWritable s) (writableT : OutputWritable t)
    (head : s.mem.read8 (s.reg 10#5) = 0xc0#8)
    (tail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes (callerBytes s)) 1 = true) :
    ∃ events left right, events.length ≤ 1200 ∧ LinkedRun base (proofView base s) events left ∧
      LinkedRun base (proofView base t) events right ∧ SerialResult s left ∧ SerialResult t right ∧
      SerialABI s left ∧ SerialABI t right := by
  let a := proofView base s
  let b := proofView base t
  let u := infinityAfterTail (entryLoaded a)
  let v := infinityAfterTail (entryLoaded b)
  have bytesA : callerBytes a = callerBytes s := caller_bytes_view ..
  have bytesB : callerBytes b = callerBytes t := caller_bytes_view ..
  have bytes : callerBytes a = callerBytes b := bytesA.trans (same.bytes.trans bytesB.symm)
  have headA : a.mem.read8 (a.reg 10#5) = 0xc0#8 := (caller_header_eq bytesA).trans head
  have headB := (caller_header_eq bytes).symm.trans headA
  have tailA : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes (callerBytes a)) 1 = true := (congrArg (fun input => EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes input) 1) bytesA).trans tail
  have tailB : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes (callerBytes b)) 1 = true := (congrArg (fun input => EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes input) 1) bytes.symm).trans tailA
  have memA := caller_memory_view base memoryS
  have memB := caller_memory_view base memoryT
  have imgA := caller_image_view imageS
  have imgB := caller_image_view imageT
  have initialA := caller_entry_access memA
  have initialB := caller_entry_access memB
  have codeA := caller_wrapper_loaded imgA
  have codeB := caller_wrapper_loaded imgB
  have grantsA := caller_wrapper_grants imgA
  have grantsB := caller_wrapper_grants imgB
  have entryWire (x : CPU) (access : EntryAccess x) (h : x.mem.read8 (x.reg 10#5) = 0xc0#8) :
      (entryLoaded x).reg 19#5 = 192#64 := by
    rw [entry_header_of_input x access.savedValid (by simpa only [BitVec.add_zero] using access.inputOutside 0 (by decide)), h]
    rfl
  have wireA := entryWire a initialA headA
  have wireB := entryWire b initialB headB
  have pcA : a.pc = base := pcS
  have pcB : b.pc = base := pcT
  obtain ⟨first, firstLen, frontA, frontB⟩ := entry_paired a b pcS pcT same.stack same.input codeA codeB grantsA grantsB
    initialA.stackWrite initialB.stackWrite initialA.headerRead initialB.headerRead
  obtain ⟨codeA', grantsA'⟩ := frontA.keeps_code codeA grantsA
  obtain ⟨codeB', grantsB'⟩ := frontB.keeps_code codeB grantsB
  obtain ⟨second, secondLen, middleA, middleB, posA, posB⟩ := infinity_scan_branch_paired (entryLoaded a) (entryLoaded b)
    ((entry_facts a).pc.trans (congrArg (· + 0x24#64) pcA))
    ((entry_facts b).pc.trans (congrArg (· + 0x24#64) pcB))
    (wireA.trans wireB.symm) wireA (by rw [(entry_facts a).input, (entry_facts b).input]; exact same.input)
    codeA' codeB' grantsA' grantsB' (caller_scan_grants memA) (caller_scan_grants memB)
    (dispatch_zero_of_input a initialA.savedValid initialA.inputOutside tailA)
    (dispatch_zero_of_input b initialB.savedValid initialB.inputOutside tailB)
  obtain ⟨codeA'', grantsA''⟩ := middleA.keeps_code codeA' grantsA'
  obtain ⟨codeB'', grantsB''⟩ := middleB.keeps_code codeB' grantsB'
  have writeA := caller_output_view base writableS
  have writeB := caller_output_view base writableT
  have permA := (caller_infinity_permissions memA imgA writeA posA).1
  have permB := (caller_infinity_permissions memB imgB writeB posB).1
  have flow : PublicFlow [0#5, 2#5, 18#5] u v := by
    refine ⟨posA.trans posB.symm, ?_⟩
    intro r hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · change u.reg 2#5 = v.reg 2#5
      rw [(infinity_tail_cursor (s := a)).1, (infinity_tail_cursor (s := b)).1]
      exact congrArg (· - 320#64) same.stack
    · change u.reg 18#5 = v.reg 18#5
      rw [(infinity_after_tail_registers (entryLoaded a)).2, (infinity_after_tail_registers (entryLoaded b)).2,
        (entry_facts a).output, (entry_facts b).output]
      exact same.output
  obtain ⟨last, lastLen, backA, backB, _, _⟩ := infinity_stores_return_paired u v posA posB codeA'' codeB'' grantsA'' grantsB''
    flow permA.x permB.x permA.y permB.y permA.z permB.z permA.reads permB.reads
  have resultA := infinity_pair_result memA imgA writeA headA tailA posA
  have resultB := infinity_pair_result memB imgB writeB headB tailB posB
  exact ⟨(first ++ second) ++ last, _, _, by simp only [List.length_append]; omega, .ofLinked ((frontA.append middleA).append backA).linked,
    .ofLinked ((frontB.append middleB).append backB).linked, resultA.view_origin, resultB.view_origin,
    (infinity_serial_abi memA imgA writeA posA).view_origin,
    (infinity_serial_abi memB imgB writeB posB).view_origin⟩

end Crypto.BlsG1Uncompress.RISCV64
