import Proofs.X86_64.SHAHeader
import Proofs.X86_64.SHAOutputBytes

namespace Crypto.X86_64.SHA

open X86

private def clearVector : Instr := ⟨.vbin .xor .x0 .x0, 4⟩

private def storeZeroVector (offset length : Nat) : Instr :=
  ⟨.vstore .dqa {base := some .rsp, disp := BitVec.ofNat 64 offset} .x0, length⟩

private def zeroStores : List (Nat × Nat) :=
  [(0,5), (16,6), (32,6), (48,6), (64,6), (80,6), (96,6), (112,6)]

private def storeInstructions (stores : List (Nat × Nat)) :=
  stores.map fun (offset, length) => storeZeroVector offset length

def zeroPaddingInstructions : List Instr := clearVector :: storeInstructions zeroStores

private theorem zero_decodes : decodeAt image 0x13 = some clearVector ∧
    (straightOffsets 0x17 (storeInstructions zeroStores)).mapM (decodeAt image) =
      some (storeInstructions zeroStores) := by decide +kernel

private theorem clear_vector_step (s : Cpu) (live : s.stopped = false) :
    X86.step clearVector s = (s.setXmm .x0 0).advance 4 := by
  simp only [clearVector, X86.step, live]
  change (s.withSimd (vbinFlags .xor (s.getXmm .x0) (s.getXmm .x0)) fun t =>
    (t.setXmm .x0 (vbinApply .xor (t.getXmm .x0) (t.getXmm .x0))).advance 4) = _
  rw [show vbinFlags .xor (s.getXmm .x0) (s.getXmm .x0) = 0#32 by rfl,
    Cpu.withSimd_zero, show vbinApply .xor (s.getXmm .x0) (s.getXmm .x0) = 0 by
      simp [vbinApply]]

set_option maxHeartbeats 1000000 in
private theorem stack_store_step (s : Cpu) (offset length : Nat) (live : s.stopped = false)
    (aligned : aligned16 (s.regs.get .rsp + BitVec.ofNat 64 offset) = true)
    (zero : s.getXmm .x0 = 0) :
    X86.step (storeZeroVector offset length) s =
      {s with rip := s.rip + BitVec.ofNat 64 length, mem := writeVector s.mem (s.regs.get .rsp + BitVec.ofNat 64 offset) 0} := by
  unfold storeZeroVector X86.step
  rw [live]
  change (if !aligned16 (s.regs.get .rsp + 0#64 + BitVec.ofNat 64 offset) then
      s.halt (.byDesign "an aligned 128-bit move at an address that is not 16-byte aligned (#GP(0))")
    else {s with rip := s.rip + BitVec.ofNat 64 length, mem := writeVector s.mem (s.regs.get .rsp + 0#64 + BitVec.ofNat 64 offset) (s.getXmm .x0)}) = _
  simp only [BitVec.add_zero, aligned, Bool.not_true, Bool.false_eq_true, if_false, zero]

private theorem alignedStore (sp : Val) (offset : Nat)
    (aligned : sp.toNat % 16 = 0) (off : offset % 16 = 0) :
    aligned16 (sp + BitVec.ofNat 64 offset) = true := by
  unfold aligned16
  apply beq_iff_eq.2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (sp + BitVec.ofNat 64 offset).toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private def zeroMemory (sp : Val) (stores : List (Nat × Nat)) (m : Mem) :=
  stores.foldl (fun m (offset, _) => writeVector m (sp + BitVec.ofNat 64 offset) 0) m

private theorem zeroMemory_frame (sp p : Val) (stores : List (Nat × Nat)) (m : Mem)
    (outside : ∀ pair ∈ stores, ∀ j, j < 16 → p ≠ sp + BitVec.ofNat 64 (pair.1 + j)) :
    (zeroMemory sp stores m).read p = m.read p := by
  induction stores generalizing m with
  | nil => rfl
  | cons pair tail ih =>
    change (zeroMemory sp tail (writeVector m (sp + BitVec.ofNat 64 pair.1) 0)).read p = _
    rw [ih _ (fun q hq => outside q (List.mem_cons_of_mem _ hq)), writeVector_frame]
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outside pair (List.mem_cons_self) j hj

private theorem differentOffset (sp : Val) (i j : Nat) (hi : i < 128) (hj : j < 128)
    (ne : i ≠ j) : sp + BitVec.ofNat 64 i ≠ sp + BitVec.ofNat 64 j := by
  intro same
  have values := congrArg (fun x => (x - sp).toNat) same
  apply ne
  simpa only [BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega)] using values

private theorem zeroMemory_byte (sp : Val) (stores : List (Nat × Nat)) (m : Mem) (i : Fin 128)
    (placed : ∀ p ∈ stores, p.1 ≤ 112)
    (coverage : ∃ p ∈ stores, p.1 ≤ i.val ∧ i.val < p.1 + 16) :
    (zeroMemory sp stores m).read (sp + BitVec.ofNat 64 i.val) = 0 := by
  induction stores generalizing m with
  | nil => simpa using coverage
  | cons pair tail ih =>
    change (zeroMemory sp tail (writeVector m (sp + BitVec.ofNat 64 pair.1) 0)).read _ = _
    by_cases covered : ∃ p ∈ tail, p.1 ≤ i.val ∧ i.val < p.1 + 16
    · exact ih _ (fun p hp => placed p (List.mem_cons_of_mem _ hp)) covered
    · obtain ⟨p, member, lo, hi⟩ := coverage
      have same : p = pair := by
        rcases List.mem_cons.mp member with eq | ht
        · exact eq
        · exact False.elim (covered ⟨p, ht, lo, hi⟩)
      subst p
      rw [zeroMemory_frame]
      · rw [show sp + BitVec.ofNat 64 i.val = sp + BitVec.ofNat 64 pair.1 +
            BitVec.ofNat 64 (i.val - pair.1) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le lo]]
        rw [vectorWriteByte _ _ _ _ (by omega)]
        simp
      · intro q hq j hj
        have bound := placed q (List.mem_cons_of_mem _ hq)
        apply differentOffset sp _ _ i.isLt (by omega)
        intro same
        apply covered
        exact ⟨q, hq, by omega, by omega⟩

private theorem zeroStores_coverage :
    ∀ i : Fin 128, ∃ p ∈ zeroStores, p.1 ≤ i.val ∧ i.val < p.1 + 16 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem stores_loaded (base : Val) (stores : List (Nat × Nat)) (off : Nat) (s : Cpu)
    (code : ImageLoaded base s) (live : s.stopped = false) (pc : s.rip = base + BitVec.ofNat 64 off)
    (aligned : (s.regs.get .rsp).toNat % 16 = 0) (zero : s.getXmm .x0 = 0)
    (wellPlaced : ∀ pair ∈ stores, pair.1 ≤ 112 ∧ pair.1 % 16 = 0 ∧ 0 < pair.2)
    (codeOutside : ∀ k, k < image.size → ∀ j, j < 128 →
      base + BitVec.ofNat 64 k ≠ s.regs.get .rsp + BitVec.ofNat 64 j)
    (length : off + ((storeInstructions stores).map Instr.len).sum ≤ functionBytes)
    (decode : (straightOffsets off (storeInstructions stores)).mapM (decodeAt image) =
      some (storeInstructions stores)) :
    ∃ out, LoadedSteps base (storeInstructions stores) s out ∧ out.stopped = false ∧
      out.rip = base + BitVec.ofNat 64 (off + ((storeInstructions stores).map Instr.len).sum) ∧
      out.regs = s.regs ∧ out.mem = zeroMemory (s.regs.get .rsp) stores s.mem := by
  induction stores generalizing off s with
  | nil =>
    exact ⟨s, .nil s, live, by simpa [storeInstructions] using pc, rfl, rfl⟩
  | cons p tail ih =>
    obtain ⟨pBound, pAlign, pLength⟩ := wellPlaced p List.mem_cons_self
    let i := storeZeroVector p.1 p.2
    let mid := {s with rip := s.rip + BitVec.ofNat 64 p.2, mem := writeVector s.mem (s.regs.get .rsp + BitVec.ofNat 64 p.1) 0}
    have midEq : X86.step i s = mid := stack_store_step s p.1 p.2 live
      (alignedStore _ _ aligned pAlign) zero
    have decoded : decodeAt image off = some i ∧
        (straightOffsets (off + p.2) (storeInstructions tail)).mapM (decodeAt image) =
          some (storeInstructions tail) := by
      simp only [storeInstructions, List.map_cons, straightOffsets, List.mapM_cons] at decode
      change (decodeAt image off >>= fun head =>
        ((straightOffsets (off + p.2) (storeInstructions tail)).mapM (decodeAt image)) >>= fun rest =>
        some (head :: rest)) = some (i :: storeInstructions tail) at decode
      cases h : decodeAt image off <;> cases t :
        (straightOffsets (off + p.2) (storeInstructions tail)).mapM (decodeAt image) <;>
        simp_all
    change off + (p.2 + ((storeInstructions tail).map Instr.len).sum) ≤ _ at length
    have one := loadedOne base s i off code live pc (by omega)
      (show off + p.2 ≤ functionBytes from by omega) decoded.1
    rw [midEq] at one
    have midCode : ImageLoaded base mid := by
      intro k hk
      show (writeVector s.mem _ 0).read _ = _
      rw [writeVector_frame, code k hk]
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact codeOutside k hk _ (by omega)
    have midPc : mid.rip = base + BitVec.ofNat 64 (off + p.2) := by
      change s.rip + BitVec.ofNat 64 p.2 = _
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨out, run, outLive, outPc, regs, mem⟩ := ih (off + p.2) mid midCode live midPc aligned zero
      (fun q h => wellPlaced q (List.mem_cons_of_mem _ h)) codeOutside
      (by omega) decoded.2
    exact ⟨out, one.append run, outLive, by simpa [storeInstructions, storeZeroVector, Nat.add_assoc] using outPc,
      regs, mem⟩

set_option maxRecDepth 8192 in
/-- The linked PXOR and eight aligned MOVDQA stores initialize the actual
padding buffer and preserve bytes outside it. -/
theorem zero_padding_loaded (base : Val) (s : Cpu) (code : ImageLoaded base s)
    (live : s.stopped = false) (pc : s.rip = base + 0x13)
    (aligned : (s.regs.get .rsp).toNat % 16 = 0)
    (codeOutside : ∀ k, k < image.size → ∀ j, j < 128 →
      base + BitVec.ofNat 64 k ≠ s.regs.get .rsp + BitVec.ofNat 64 j) :
    ∃ out, LoadedSteps base zeroPaddingInstructions s out ∧ out.stopped = false ∧
      out.rip = base + 0x46 ∧ out.regs = s.regs ∧
      (∀ i : Fin 128, out.mem.read (s.regs.get .rsp + BitVec.ofNat 64 i.val) = 0) ∧
      ∀ p, (∀ j, j < 128 → p ≠ s.regs.get .rsp + BitVec.ofNat 64 j) →
        out.mem.read p = s.mem.read p := by
  let mid := (s.setXmm .x0 0).advance 4
  have one := loadedOne base s clearVector 0x13 code live pc (by decide) (by decide) zero_decodes.1
  rw [show X86.step clearVector s = mid from clear_vector_step s live] at one
  have positions : ∀ p ∈ zeroStores, p.1 ≤ 112 ∧ p.1 % 16 = 0 ∧ 0 < p.2 := by
    intro p h
    exact of_decide_eq_true (List.all_eq_true.mp
      (show zeroStores.all (fun p => decide (p.1 ≤ 112 ∧ p.1 % 16 = 0 ∧ 0 < p.2)) = true by decide) p h)
  obtain ⟨out, run, outLive, outPc, regs, mem⟩ := stores_loaded base zeroStores 0x17 mid code live
    (by change s.rip + 4 = _; simp [pc, BitVec.add_assoc]) aligned
    (show (s.setXmm .x0 0).getXmm .x0 = 0 from Cpu.getXmm_setXmm_same ..)
    positions codeOutside (by decide) zero_decodes.2
  refine ⟨out, one.append run, outLive, outPc, regs, ?_, ?_⟩
  · intro i
    rw [mem]
    exact zeroMemory_byte _ _ _ i (fun p h => (positions p h).1) (zeroStores_coverage i)
  · intro p outside
    rw [mem]
    apply zeroMemory_frame
    intro pair member j hj
    exact outside _ (by have := (positions pair member).1; omega)

private theorem store_trace_footprint {base stores s out events}
    (run : ObservedSteps base (storeInstructions stores) s out events)
    (valid : ∀ pair ∈ stores, pair.1 % 16 = 0 ∧ pair.1 + 16 ≤ 128)
    (aligned : (s.regs.get .rsp).toNat % 16 = 0)
    (zero : s.getXmm .x0 = 0) :
    BoundedAccesses (fun _ => False) (Span (s.regs.get .rsp) 128) events := by
  induction stores generalizing s events with
  | nil =>
    cases run
    intro e h
    cases h
  | cons pair stores ih =>
    cases run with
    | @step i code s mid out a events fetched ran accessed rest =>
      obtain ⟨live,step⟩ := ObservedSteps.exec_of_loaded fetched ran
      have first := valid pair List.mem_cons_self
      have step := (stack_store_step s pair.1 pair.2 live (alignedStore _ _ aligned first.1) zero).symm.trans step
      have sameSP : mid.regs.get .rsp = s.regs.get .rsp := by rw [← step]
      have sameX : mid.getXmm .x0 = 0 := by rw [← step]; exact zero
      have tail := ih rest (fun p h => valid p (List.mem_cons_of_mem _ h))
        (by rw [sameSP]; exact aligned) sameX
      rw [sameSP] at tail
      refine BoundedAccesses.cons ?_ tail
      intro access member p hit
      change some [⟨true, s.regs.get .rsp + 0#64 + BitVec.ofNat 64 pair.1, 16⟩] = some a at accessed
      rw [← Option.some.inj accessed] at member
      obtain rfl := List.mem_singleton.mp member
      obtain ⟨j,hj,rfl⟩ := hit
      refine ⟨pair.1+j, by change j < 16 at hj; omega,?_⟩
      rw [BitVec.add_zero, BitVec.ofNat_add, BitVec.add_assoc]

theorem zero_padding_data_footprint {base s out events}
    (run : ObservedSteps base zeroPaddingInstructions s out events)
    (aligned : (s.regs.get .rsp).toNat % 16 = 0) :
    BoundedAccesses (fun _ => False) (Span (s.regs.get .rsp) 128) events := by
  cases run with
  | @step i code s mid out accesses events fetched ran observed more =>
    obtain ⟨live,step⟩ := ObservedSteps.exec_of_loaded fetched ran
    have step := (clear_vector_step s live).symm.trans step
    have sp : mid.regs.get .rsp = s.regs.get .rsp := by rw [← step]; rfl
    have zero : mid.getXmm .x0 = 0 := by rw [← step, xmm_after_advance, Cpu.getXmm_setXmm_same]
    have valid : ∀ pair ∈ zeroStores, pair.1 % 16 = 0 ∧ pair.1 + 16 ≤ 128 := by
      intro pair h
      exact of_decide_eq_true (List.all_eq_true.mp
        (show zeroStores.all (fun p => decide (p.1 % 16 = 0 ∧ p.1 + 16 ≤ 128)) = true by decide +kernel) _ h)
    have tail := store_trace_footprint more valid (by rw [sp]; exact aligned) zero
    rw [sp] at tail
    refine BoundedAccesses.cons ?_ tail
    intro access member
    change some [] = some accesses at observed
    rw [← Option.some.inj observed] at member
    cases member


private theorem store_trace_eq {base stores s t out other left right}
    (l : ObservedSteps base (storeInstructions stores) s out left)
    (r : ObservedSteps base (storeInstructions stores) t other right)
    (valid : ∀ pair ∈ stores, pair.1 % 16 = 0)
    (aligned : (s.regs.get .rsp).toNat % 16 = 0)
    (zero : s.getXmm .x0 = 0) (zero' : t.getXmm .x0 = 0)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    left = right := by
  induction stores generalizing s t left right with
  | nil =>
    cases l
    cases r
    rfl
  | cons pair stores ih =>
    change ObservedSteps base ([storeZeroVector pair.1 pair.2] ++ storeInstructions stores) s out left at l
    change ObservedSteps base ([storeZeroVector pair.1 pair.2] ++ storeInstructions stores) t other right at r
    obtain ⟨a,la,lb,rfl,l1,l2⟩ := l.splitAt
    obtain ⟨b,ra,rb,rfl,r1,r2⟩ := r.splitAt
    have offset := valid pair List.mem_cons_self
    have alignA := alignedStore _ pair.1 aligned offset
    have alignB : aligned16 (t.regs.get .rsp + BitVec.ofNat 64 pair.1) = true := by rw [← sp,alignA]
    obtain ⟨live,step⟩ := l1.single_step
    obtain ⟨live',step'⟩ := r1.single_step
    rw [stack_store_step _ _ _ live alignA zero] at step
    rw [stack_store_step _ _ _ live' alignB zero'] at step'
    have aSP : a.regs.get .rsp = s.regs.get .rsp := by rw [← step]
    have bSP : b.regs.get .rsp = t.regs.get .rsp := by rw [← step']
    have aPC : a.rip = b.rip := by rw [← step,← step']; change s.rip + _ = t.rip + _; rw [pc]
    have nextSP : a.regs.get .rsp = b.regs.get .rsp := by rw [aSP,bSP,sp]
    have data : accessTrace (storeZeroVector pair.1 pair.2) s = accessTrace (storeZeroVector pair.1 pair.2) t := by
      change some [(⟨true,s.regs.get .rsp + 0#64 + BitVec.ofNat 64 pair.1,16⟩ : Crypto.ARM64.Imported.DataAccess)] =
        some [(⟨true,t.regs.get .rsp + 0#64 + BitVec.ofNat 64 pair.1,16⟩ : Crypto.ARM64.Imported.DataAccess)]
      rw [sp]
    rw [l1.single_trace_eq r1 pc sp aPC nextSP data,
      ih l2 r2 (fun p h => valid p (List.mem_cons_of_mem _ h)) (by rw [aSP]; exact aligned)
        (by rw [← step]; exact zero) (by rw [← step']; exact zero') aPC nextSP]

theorem zero_padding_trace_eq {base s t out other left right}
    (l : ObservedSteps base zeroPaddingInstructions s out left)
    (r : ObservedSteps base zeroPaddingInstructions t other right)
    (aligned : (s.regs.get .rsp).toNat % 16 = 0)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) : left = right := by
  change ObservedSteps base ([clearVector] ++ storeInstructions zeroStores) s out left at l
  change ObservedSteps base ([clearVector] ++ storeInstructions zeroStores) t other right at r
  obtain ⟨a,la,lb,rfl,l1,l2⟩ := l.splitAt
  obtain ⟨b,ra,rb,rfl,r1,r2⟩ := r.splitAt
  obtain ⟨live,step⟩ := l1.single_step
  obtain ⟨live',step'⟩ := r1.single_step
  rw [clear_vector_step _ live] at step
  rw [clear_vector_step _ live'] at step'
  have aSP : a.regs.get .rsp = s.regs.get .rsp := by rw [← step]; rfl
  have bSP : b.regs.get .rsp = t.regs.get .rsp := by rw [← step']; rfl
  have nextPC : a.rip = b.rip := by rw [← step,← step']; change s.rip + (4 : Val) = t.rip + 4; rw [pc]
  have nextSP : a.regs.get .rsp = b.regs.get .rsp := by rw [aSP,bSP,sp]
  have valid : ∀ pair ∈ zeroStores, pair.1 % 16 = 0 := by
    intro pair h
    exact of_decide_eq_true (List.all_eq_true.mp
      (show zeroStores.all (fun p => decide (p.1 % 16 = 0)) = true by decide +kernel) _ h)
  rw [l1.single_trace_eq r1 pc sp nextPC nextSP rfl,
    store_trace_eq l2 r2 valid (by rw [aSP]; exact aligned)
      (by rw [← step,xmm_after_advance,Cpu.getXmm_setXmm_same])
      (by rw [← step',xmm_after_advance,Cpu.getXmm_setXmm_same]) nextPC nextSP]

end Crypto.X86_64.SHA
