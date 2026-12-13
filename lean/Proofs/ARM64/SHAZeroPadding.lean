import Proofs.ARM64.SHAHeader

namespace Crypto.ARM64.SHA

open Crypto.ARM64.Imported (write64_cells_outside region_store_delta canWrite_write64 nonvolatile)

private def clearPair (i : Nat) : Arm64.Instr :=
  .stp .W64 .xzr .xzr (.Offset .sp (BitVec.ofNat 64 (16 * i)))

private theorem clear_decodes : ∀ i : Fin 8,
    Arm64.decode imageWords[4 + i.val]! = some (clearPair i.val) := by decide +kernel

private def zeroPairs (s : Arm64.State) (n : Nat) : Arm64.Memory :=
  (List.range (2*n)).foldl (fun m i => m.write64 (s.sp + BitVec.ofNat 64 (8*i)) 0) s.mem

private theorem zeroPairs_next (s : Arm64.State) (n : Nat) :
    zeroPairs s (n + 1) =
      ((zeroPairs s n).write64 (s.sp + BitVec.ofNat 64 (16*n)) 0).write64 (s.sp + BitVec.ofNat 64 (16*n+8)) 0 := by
  unfold zeroPairs
  rw [show 2 * (n + 1) = (2*n + 1) + 1 by omega, List.range_succ, List.range_succ]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [show 8 * (2*n) = 16*n by omega, show 8 * (2*n+1) = 16*n+8 by omega]

private theorem clear_pair_eval (base : BitVec 64) (s : Arm64.State) (i : Nat) (aligned : s.spAligned = true)
    (lo : s.mem.canWrite (s.sp + BitVec.ofNat 64 (16*i)) 8 = true)
    (hi : s.mem.canWrite (s.sp + BitVec.ofNat 64 (16*i+8)) 8 = true) :
    (program base).evalInst (clearPair i) s =
      (s.setMem ((s.mem.write64 (s.sp + BitVec.ofNat 64 (16*i)) 0).write64 (s.sp + BitVec.ofNat 64 (16*i+8)) 0)).advancePC := by
  change Arm64.execInstWithSvc Arm64.noSyscalls (clearPair i) s = _
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hi ⊢
  simp [clearPair, Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.writeSized,
    aligned, lo, hi]

private theorem zeroPairs_frame (s : Arm64.State) (n : Nat) (h : n ≤ 8) (p : BitVec 64)
    (outside : 128 ≤ (p - s.sp).toNat) : (zeroPairs s n).cells p = s.mem.cells p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zeroPairs_next, write64_cells_outside, write64_cells_outside, ih (by omega)]
    · exact region_store_delta s.sp p (16*n) 128 8 (by omega) outside
    · exact region_store_delta s.sp p (16*n+8) 128 8 (by omega) outside

private theorem write_frame (s : Arm64.State) (n : Nat) (p : BitVec 64) (w : Nat) :
    (zeroPairs s n).canWrite p w = s.mem.canWrite p w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [zeroPairs_next, canWrite_write64, canWrite_write64, ih]

private theorem zero_pairs_readable (s : Arm64.State) (n : Nat) (p : BitVec 64) (w : Nat)
    (before : s.mem.canRead p w = true) : (zeroPairs s n).canRead p w = true := by
  induction n with
  | zero => exact before
  | succ n ih =>
    rw [zeroPairs_next]
    exact Crypto.ARM64.Imported.canRead_write64 _ _ _ _ _
      (Crypto.ARM64.Imported.canRead_write64 _ _ _ _ _ ih)


private def zeroState (base : BitVec 64) (s : Arm64.State) (n : Nat) : Arm64.State :=
  (s.setMem (zeroPairs s n)).setPC (base + BitVec.ofNat 64 (16+4*n))

private theorem zero_step {base s n} (within : n < 8)
    (code : (program base).CodeLoaded s.mem) (aligned : s.spAligned = true)
    (writable : ∀ i : Fin 16, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*i.val)) 8 = true)
    (outside : ∀ j, j < (program base).code.length → 128 ≤ (base + BitVec.ofNat 64 j - s.sp).toNat) :
    (program base).CodeLoaded (zeroState base s n).mem ∧
      (program base).evalInst (clearPair n) (zeroState base s n) = zeroState base s (n+1) := by
  let a := (s.setMem (zeroPairs s n)).setPC (base + BitVec.ofNat 64 (16+4*n))
  obtain ⟨ba, bl, bytes⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp code
  have codeA : (program base).CodeLoaded a.mem := by
    apply Crypto.ARM64.Imported.codeLoaded_iff.mpr
    refine ⟨ba, bl, ?_⟩
    intro j hj
    have cell : a.mem.cells ((program base).base + BitVec.ofNat 64 j) =
        s.mem.cells ((program base).base + BitVec.ofNat 64 j) :=
      zeroPairs_frame s n (by omega) _ (outside j hj)
    simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, cell] using bytes j hj
  have aPc : a.pc = base + BitVec.ofNat 64 (4 * (4+n)) := by
    change base + BitVec.ofNat 64 (16+4*n) = _
    rw [Nat.mul_add]
  have lo : a.mem.canWrite (a.sp + BitVec.ofNat 64 (16*n)) 8 = true := by
    change (zeroPairs s n).canWrite (s.sp + BitVec.ofNat 64 (16*n)) 8 = true
    rw [write_frame, show 16*n = 8*(2*n) by omega]
    exact writable ⟨2*n, by omega⟩
  have hi : a.mem.canWrite (a.sp + BitVec.ofNat 64 (16*n+8)) 8 = true := by
    change (zeroPairs s n).canWrite (s.sp + BitVec.ofNat 64 (16*n+8)) 8 = true
    rw [write_frame, show 16*n+8 = 8*(2*n+1) by omega]
    exact writable ⟨2*n+1, by omega⟩
  have eq : (program base).evalInst (clearPair n) a =
      (s.setMem (zeroPairs s (n+1))).setPC (base + BitVec.ofNat 64 (16+4*(n+1))) := by
    rw [clear_pair_eval base a n aligned lo hi, zeroPairs_next]
    have next : base + BitVec.ofNat 64 (16+4*n) + 4#64 =
        base + BitVec.ofNat 64 (16+4*(n+1)) := by
      have off : 16+4*(n+1) = 16+4*n+4 := by omega
      rw [off, show BitVec.ofNat 64 (16+4*n+4) = BitVec.ofNat 64 (16+4*n) + 4#64 by rw [BitVec.ofNat_add], BitVec.add_assoc]
    simp [a, Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC, next]
  exact ⟨codeA,eq⟩

private theorem zero_pairs_paired {base s t n} (h : n ≤ 8)
    (code : (program base).CodeLoaded s.mem) (code' : (program base).CodeLoaded t.mem)
    (live : s.status = .Running) (live' : t.status = .Running)
    (pc : s.pc = base + 0x10) (pc' : t.pc = base + 0x10)
    (aligned : s.spAligned = true) (aligned' : t.spAligned = true)
    (writable : ∀ i : Fin 16, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*i.val)) 8 = true)
    (writable' : ∀ i : Fin 16, t.mem.canWrite (t.sp + BitVec.ofNat 64 (8*i.val)) 8 = true)
    (outside : ∀ j, j < (program base).code.length → 128 ≤ (base + BitVec.ofNat 64 j - s.sp).toNat)
    (sp : s.sp = t.sp) :
    PairedExecution base s t (zeroState base s n) (zeroState base t n) := by
  induction n with
  | zero =>
    have same (u : Arm64.State) (h : u.pc = base + 0x10) : zeroState base u 0 = u := by
      change u.setPC (base + 0x10) = u
      rw [← h]
      cases u
      rfl
    rw [same s pc,same t pc']
    exact .refl
  | succ n ih =>
    have within : n < 8 := by omega
    obtain ⟨left,lEval⟩ := zero_step within code aligned writable outside
    obtain ⟨right,rEval⟩ := zero_step within code' aligned' writable' (by rw [← sp]; exact outside)
    have pos (u : Arm64.State) : (zeroState base u n).pc = base + BitVec.ofNat 64 (4 * (4+n)) := by
      change base + BitVec.ofNat 64 (16+4*n) = _
      rw [Nat.mul_add]
    have eq : dataAccesses (clearPair n) (zeroState base s n) =
        dataAccesses (clearPair n) (zeroState base t n) := by
      unfold clearPair dataAccesses Crypto.ARM64.Imported.dataAccesses
      change [(⟨true,s.sp + BitVec.ofNat 64 (16*n),8⟩ : Crypto.ARM64.Imported.DataAccess),
          ⟨true,s.sp + BitVec.ofNat 64 (16*n) + 8,8⟩] =
        [(⟨true,t.sp + BitVec.ofNat 64 (16*n),8⟩ : Crypto.ARM64.Imported.DataAccess),
          ⟨true,t.sp + BitVec.ofNat 64 (16*n) + 8,8⟩]
      rw [sp]
    have last := loaded_instruction_paired (base := base) (i := clearPair n) ⟨4+n,by omega⟩
      left right live live' (pos s) (pos t) (clear_decodes ⟨n,within⟩) rfl sp
      (by rw [lEval,rEval]; rfl) (by rw [lEval,rEval]; exact sp) eq
    rw [lEval,rEval] at last
    exact (ih (by omega)).append last

private theorem zero_pairs_run (base : BitVec 64) (s : Arm64.State) (n : Nat) (h : n ≤ 8)
    (code : (program base).CodeLoaded s.mem) (live : s.status = .Running) (pc : s.pc = base + 0x10)
    (aligned : s.spAligned = true)
    (writable : ∀ i : Fin 16, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*i.val)) 8 = true)
    (outside : ∀ j, j < (program base).code.length → 128 ≤ (base + BitVec.ofNat 64 j - s.sp).toNat) :
    ObservedExecution base s ((s.setMem (zeroPairs s n)).setPC (base + BitVec.ofNat 64 (16+4*n))) := by
  induction n with
  | zero =>
    have same : (s.setMem (zeroPairs s 0)).setPC (base + BitVec.ofNat 64 (16 + 4*0)) = s := by
      change s.setPC (base + 16#64) = s
      change s.pc = base + 16#64 at pc
      rw [← pc]
      cases s
      rfl
    rw [same]
    exact ObservedExecution.refl base s
  | succ n ih =>
    let a := (s.setMem (zeroPairs s n)).setPC (base + BitVec.ofNat 64 (16+4*n))
    have within : n < 8 := by omega
    obtain ⟨ba, bl, bytes⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp code
    have codeA : (program base).CodeLoaded a.mem := by
      apply Crypto.ARM64.Imported.codeLoaded_iff.mpr
      refine ⟨ba, bl, ?_⟩
      intro j hj
      have cell : a.mem.cells ((program base).base + BitVec.ofNat 64 j) =
          s.mem.cells ((program base).base + BitVec.ofNat 64 j) :=
        zeroPairs_frame s n (by omega) _ (outside j hj)
      simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, cell] using bytes j hj
    have aPc : a.pc = base + BitVec.ofNat 64 (4 * (4+n)) := by
      change base + BitVec.ofNat 64 (16+4*n) = _
      rw [Nat.mul_add]
    have r := loaded_instruction base a ⟨4+n, by omega⟩ (clearPair n) codeA live aPc
      (clear_decodes ⟨n,within⟩)
    have lo : a.mem.canWrite (a.sp + BitVec.ofNat 64 (16*n)) 8 = true := by
      change (zeroPairs s n).canWrite (s.sp + BitVec.ofNat 64 (16*n)) 8 = true
      rw [write_frame, show 16*n = 8*(2*n) by omega]
      exact writable ⟨2*n, by omega⟩
    have hi : a.mem.canWrite (a.sp + BitVec.ofNat 64 (16*n+8)) 8 = true := by
      change (zeroPairs s n).canWrite (s.sp + BitVec.ofNat 64 (16*n+8)) 8 = true
      rw [write_frame, show 16*n+8 = 8*(2*n+1) by omega]
      exact writable ⟨2*n+1, by omega⟩
    have eq : (program base).evalInst (clearPair n) a =
        (s.setMem (zeroPairs s (n+1))).setPC (base + BitVec.ofNat 64 (16+4*(n+1))) := by
      rw [clear_pair_eval base a n aligned lo hi, zeroPairs_next]
      have next : base + BitVec.ofNat 64 (16+4*n) + 4#64 =
          base + BitVec.ofNat 64 (16+4*(n+1)) := by
        have off : 16+4*(n+1) = 16+4*n+4 := by omega
        rw [off, show BitVec.ofNat 64 (16+4*n+4) = BitVec.ofNat 64 (16+4*n) + 4#64 by rw [BitVec.ofNat_add], BitVec.add_assoc]
      simp [a, Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC, next]
    rw [eq] at r
    exact chain (ih (by omega)) r

private theorem zero_pairs_as_words (s : Arm64.State) :
    zeroPairs s 8 = Crypto.ARM64.Imported.zeroPadMemory {s with sp := s.sp - 288#64} := by
  unfold zeroPairs Crypto.ARM64.Imported.zeroPadMemory
  apply congrArg (fun f : Arm64.Memory → Nat → Arm64.Memory => (List.range 16).foldl f s.mem)
  funext m i
  change m.write64 (s.sp + BitVec.ofNat 64 (8*i)) 0 =
    m.write64 ((s.sp - 288#64) + BitVec.ofNat 64 (288+8*i)) 0
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem zero_padding_loaded (base : BitVec 64) (s : Arm64.State) (code : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 0x10) (aligned : s.spAligned = true)
    (writable : ∀ i : Fin 16, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*i.val)) 8 = true)
    (outside : ∀ j, j < (program base).code.length → 128 ≤ (base + BitVec.ofNat 64 j - s.sp).toNat) :
    ∃ out, ObservedExecution base s out ∧ out.pc = base + 0x30 ∧ out.status = s.status ∧
      out.sp = s.sp ∧ out.regs = s.regs ∧ out.fpsr = s.fpsr ∧
      PreservedVectors s out ∧ out.tpidrEl0 = s.tpidrEl0 ∧
      (∀ i : Fin 128, out.mem.read8 (s.sp + BitVec.ofNat 64 i.val) = 0) ∧
      (∀ p, 128 ≤ (p - s.sp).toNat → out.mem.cells p = s.mem.cells p) ∧
      (∀ p n, out.mem.canWrite p n = s.mem.canWrite p n) ∧
      (∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true) := by
  refine ⟨_, zero_pairs_run base s 8 (by decide) code live pc aligned writable outside,
    rfl, rfl, rfl, rfl, rfl, (fun _ _ _ => rfl), rfl, ?_, zeroPairs_frame s 8 (by decide), write_frame s 8, zero_pairs_readable s 8⟩
  intro i
  change (zeroPairs s 8).read8 _ = _
  rw [zero_pairs_as_words]
  have byte := Crypto.ARM64.Imported.zeroPadMemory_byte {s with sp := s.sp - 288#64} i
  rw [show ({s with sp := s.sp - 288#64} : Arm64.State).sp + 288#64 = s.sp from
    BitVec.sub_add_cancel _ _] at byte
  exact byte


structure ZeroReady (base : BitVec 64) (s out : Arm64.State) : Prop where
  pc : out.pc = base + 0x30
  stack : out.sp = s.sp
  regs : out.regs = s.regs
  live : out.status = s.status
  frame : ∀ p, 128 ≤ (p - s.sp).toNat → out.mem.cells p = s.mem.cells p
  writable : ∀ p n, out.mem.canWrite p n = s.mem.canWrite p n
  readable : ∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true

theorem zero_padding_paired {base s t}
    (code : (program base).CodeLoaded s.mem) (code' : (program base).CodeLoaded t.mem)
    (live : s.status = .Running) (live' : t.status = .Running)
    (pc : s.pc = base + 0x10) (pc' : t.pc = base + 0x10)
    (aligned : s.spAligned = true) (aligned' : t.spAligned = true)
    (writable : ∀ i : Fin 16, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*i.val)) 8 = true)
    (writable' : ∀ i : Fin 16, t.mem.canWrite (t.sp + BitVec.ofNat 64 (8*i.val)) 8 = true)
    (outside : ∀ j, j < (program base).code.length → 128 ≤ (base + BitVec.ofNat 64 j - s.sp).toNat)
    (sp : s.sp = t.sp) :
    ∃ out other, PairedExecution base s t out other ∧ ZeroReady base s out ∧ ZeroReady base t other := by
  have ready (u : Arm64.State) : ZeroReady base u (zeroState base u 8) :=
    ⟨rfl,rfl,rfl,rfl,zeroPairs_frame u 8 (by decide),write_frame u 8,zero_pairs_readable u 8⟩
  exact ⟨_,_,zero_pairs_paired (n := 8) (by decide) code code' live live' pc pc' aligned aligned'
    writable writable' outside sp,ready s,ready t⟩

end Crypto.ARM64.SHA
