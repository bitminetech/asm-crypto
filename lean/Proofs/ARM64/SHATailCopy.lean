import Proofs.ARM64.SHAPaddingSetup

namespace Crypto.ARM64.SHA

open Crypto.ARM64.Imported (addWithCarry64_add carry64_sub_ge nonvolatile cells_write8_outside
  byte128_store_outside byte128_address_inj canWrite_write8 canRead_write8)

private def compare : Arm64.Instr := .addSubShift .W64 .SUBS .xzr .x6 .x17 .LSL 0
private def exitCopy : Arm64.Instr := .bCond .CS 20
private def loadByte : Arm64.Instr := .ldr .W32 .B8 false .x7 (.RegOffset .x5 .x6 .UXTX 0)
private def storeByte : Arm64.Instr := .str .B8 .x7 (.RegOffset .sp .x6 .UXTX 0)
private def incCopy : Arm64.Instr := .addSubImm .W64 .ADD .x6 .x6 1 false
private def repeatCopy : Arm64.Instr := .b (-20)

private def compareState (s : Arm64.State) : Arm64.State :=
  s.setPState (Arm64.AddWithCarry64 (s.readReg64 .x6) (~~~ s.readReg64 .x17) true).2

private def copyGate (base : BitVec 64) (s : Arm64.State) : Arm64.State :=
  (compareState s).setPC (if (s.readReg64 .x6).toNat < (s.readReg64 .x17).toNat
    then base + 0x48 else base + 0x58)

private theorem copy_gate (base : BitVec 64) (s : Arm64.State) (code : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 0x40) :
    ObservedExecution base s (copyGate base s) := by
  let a := (compareState s).advancePC
  have head := loaded_instruction base s ⟨16, by decide⟩ compare code live pc (by decide +kernel)
  have evalHead : (program base).evalInst compare s = a := by
    change Arm64.execInstWithSvc Arm64.noSyscalls compare s = _
    simp [a, compareState, compare, Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg]
  rw [evalHead] at head
  have ap : a.pc = base + 0x44#64 := by change s.pc + 4 = _; simp [pc, BitVec.add_assoc]
  have tail := loaded_instruction base a ⟨17, by decide⟩ exitCopy code live ap (by decide +kernel)
  have evalTail : (program base).evalInst exitCopy a = copyGate base s := by
    change Arm64.execInstWithSvc Arm64.noSyscalls exitCopy a = _
    by_cases h : (s.readReg64 .x6).toNat < (s.readReg64 .x17).toNat
    · have opposite := Nat.not_le.mpr h
      simp [a, compareState, copyGate, exitCopy, Arm64.execInstWithSvc, Arm64.ConditionHolds,
        Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC, carry64_sub_ge,
        h, opposite, pc, BitVec.add_assoc]
    · have ge := Nat.le_of_not_gt h
      simp [a, compareState, copyGate, exitCopy, Arm64.execInstWithSvc, Arm64.ConditionHolds,
        Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC, carry64_sub_ge,
        h, ge, pc, BitVec.add_assoc]
  rw [evalTail] at tail
  exact chain head tail

private def copiedByte (s : Arm64.State) : BitVec 8 :=
  s.mem.read8 (s.readReg64 .x5 + s.readReg64 .x6)

private def copyNext (base : BitVec 64) (s : Arm64.State) : Arm64.State :=
  let a := (copyGate base s).writeReg64 .x7 ((copiedByte s).zeroExtend 64)
  let b := a.setMem (s.mem.write8 (s.sp + s.readReg64 .x6) (copiedByte s))
  (b.writeReg64 .x6 (s.readReg64 .x6 + 1)).setPC (base + 0x40)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 650000 in
private theorem copy_cycle (base : BitVec 64) (s : Arm64.State) (code : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 0x40)
    (less : (s.readReg64 .x6).toNat < (s.readReg64 .x17).toNat) (align : s.spAligned = true)
    (readable : s.mem.canRead (s.readReg64 .x5 + s.readReg64 .x6) 1 = true)
    (writable : s.mem.canWrite (s.sp + s.readReg64 .x6) 1 = true)
    (frame : ∀ j, j < (program base).code.length →
      base + BitVec.ofNat 64 j ≠ s.sp + s.readReg64 .x6) :
    ObservedExecution base s (copyNext base s) := by
  let a := copyGate base s
  let b := (a.writeReg64 .x7 ((copiedByte s).zeroExtend 64)).advancePC
  let c := (b.setMem (s.mem.write8 (s.sp + s.readReg64 .x6) (copiedByte s))).advancePC
  let d := (c.writeReg64 .x6 (s.readReg64 .x6 + 1)).advancePC
  have gate := copy_gate base s code live pc
  have ap : a.pc = base + 0x48#64 := by simp [a, copyGate, Arm64.State.setPC, less]
  have r1 := loaded_instruction base a ⟨18, by decide⟩ loadByte code live ap (by decide +kernel)
  have eval1 : (program base).evalInst loadByte a = b := by
    change Arm64.execInstWithSvc Arm64.noSyscalls loadByte a = _
    have ax : a.mem.canRead (a.readReg64 .x5 + a.readReg64 .x6) 1 = true := readable
    simp [loadByte, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.extendVal, Arm64.MemWidth.bytes,
      Arm64.Memory.readSized, Arm64.State.writeReg, ax, b, copiedByte]
    rfl
  rw [eval1] at r1
  have bp : b.pc = base + 0x4c#64 := by change a.pc + 4 = _; simp [ap, BitVec.add_assoc]
  have r2 := loaded_instruction base b ⟨19, by decide⟩ storeByte code live bp (by decide +kernel)
  have eval2 : (program base).evalInst storeByte b = c := by
    change Arm64.execInstWithSvc Arm64.noSyscalls storeByte b = _
    have bw : b.mem.canWrite (b.sp + b.readReg64 .x6) 1 = true := writable
    have ba : b.spAligned = true := align
    simp [storeByte, Arm64.execInstWithSvc, Arm64.execStr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.extendVal, Arm64.MemWidth.bytes,
      Arm64.Memory.writeSized, ba, bw, c]
    have value : b.readReg64 .x7 = (copiedByte s).zeroExtend 64 := rfl
    rw [value]
    change (b.setMem (s.mem.write8 _ (((copiedByte s).setWidth 64).setWidth 8))).advancePC = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), BitVec.setWidth_eq]
    rfl
  rw [eval2] at r2
  have updated : (program base).CodeLoaded c.mem := by
    obtain ⟨ba, bl, bytes⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp code
    apply Crypto.ARM64.Imported.codeLoaded_iff.mpr
    refine ⟨ba,bl,?_⟩
    intro j hj
    have cell : c.mem.cells ((program base).base + BitVec.ofNat 64 j) =
        s.mem.cells ((program base).base + BitVec.ofNat 64 j) :=
      cells_write8_outside s.mem _ _ _ (frame j hj)
    simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, cell] using bytes j hj
  have cp : c.pc = base + 0x50#64 := by change b.pc + 4 = _; simp [bp, BitVec.add_assoc]
  have r3 := loaded_instruction base c ⟨20, by decide⟩ incCopy updated live cp (by decide +kernel)
  have eval3 : (program base).evalInst incCopy c = d := by
    change Arm64.execInstWithSvc Arm64.noSyscalls incCopy c = _
    simp [incCopy, d, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add]
    rfl
  rw [eval3] at r3
  have dp : d.pc = base + 0x54#64 := by change c.pc + 4 = _; simp [cp, BitVec.add_assoc]
  have r4 := loaded_instruction base d ⟨21, by decide⟩ repeatCopy updated live dp (by decide +kernel)
  have eval4 : (program base).evalInst repeatCopy d = copyNext base s := by
    change Arm64.execInstWithSvc Arm64.noSyscalls repeatCopy d = _
    simp only [repeatCopy, Arm64.execInstWithSvc, dp, BitVec.add_assoc]
    rfl
  rw [eval4] at r4
  exact chain gate (chain r1 (chain r2 (chain r3 r4)))


structure TailCopied (s out : Arm64.State) (n : Nat) : Prop where
  live : out.status = s.status
  sp : out.sp = s.sp
  index : out.readReg64 .x6 = BitVec.ofNat 64 n
  gpr : ∀ r, r ≠ .x6 → r ≠ .x7 → out.readReg64 r = s.readReg64 r
  fpsr : out.fpsr = s.fpsr
  vectors : PreservedVectors s out
  threadPointer : out.tpidrEl0 = s.tpidrEl0
  frame : ∀ p, n ≤ (p - s.sp).toNat → out.mem.cells p = s.mem.cells p
  bytes : ∀ i, i < n → out.mem.read8 (s.sp + BitVec.ofNat 64 i) =
    s.mem.read8 (s.readReg64 .x5 + BitVec.ofNat 64 i)
  writable : ∀ p w, out.mem.canWrite p w = s.mem.canWrite p w
  readable : ∀ p w, s.mem.canRead p w = true → out.mem.canRead p w = true

private theorem next_gpr (base : BitVec 64) (s : Arm64.State) (r : Arm64.Reg)
    (h6 : r ≠ .x6) (h7 : r ≠ .x7) : (copyNext base s).readReg64 r = s.readReg64 r := by
  cases r with
  | sp | xzr => rfl
  | gpr i =>
    have i6 : i ≠ 6#5 := fun eq => h6 (congrArg Arm64.Reg.gpr eq)
    have i7 : i ≠ 7#5 := fun eq => h7 (congrArg Arm64.Reg.gpr eq)
    simp [copyNext, copyGate, compareState, Arm64.State.setPState, Arm64.State.setPC, Arm64.State.setMem,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, i6, i7]

set_option maxRecDepth 8192 in
private theorem copy_prefix (base : BitVec 64) (s : Arm64.State) (r n : Nat) (limit : n ≤ r) (small : r < 64)
    (code : (program base).CodeLoaded s.mem) (live : s.status = .Running) (pc : s.pc = base + 0x40)
    (rem : (s.readReg64 .x17).toNat = r) (index : s.readReg64 .x6 = 0#64)
    (align : s.spAligned = true)
    (reads : ∀ i, i < r → s.mem.canRead (s.readReg64 .x5 + BitVec.ofNat 64 i) 1 = true)
    (inputOutside : ∀ i, i < r → 128 ≤ (s.readReg64 .x5 + BitVec.ofNat 64 i - s.sp).toNat)
    (writes : ∀ i, i < r → s.mem.canWrite (s.sp + BitVec.ofNat 64 i) 1 = true)
    (codeOutside : ∀ j, j < (program base).code.length → 128 ≤ (base + BitVec.ofNat 64 j - s.sp).toNat) :
    ∃ out, ObservedExecution base s out ∧ out.pc = base + 0x40 ∧ TailCopied s out n := by
  induction n with
  | zero => exact ⟨s, ObservedExecution.refl base s, pc, ⟨rfl, rfl, index, fun _ _ _ => rfl, rfl, (fun _ _ _ => rfl), rfl, fun _ _ => rfl,
      fun _ h => by omega, fun _ _ => rfl, fun _ _ h => h⟩⟩
  | succ n ih =>
    obtain ⟨a, before, ap, copied⟩ := ih (by omega)
    have ab : a.readReg64 .x5 = s.readReg64 .x5 := copied.gpr _ (by decide) (by decide)
    have ar : (a.readReg64 .x17).toNat = r := by rw [copied.gpr _ (by decide) (by decide), rem]
    have ai : (a.readReg64 .x6).toNat = n := by
      rw [copied.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have less : (a.readReg64 .x6).toNat < (a.readReg64 .x17).toNat := by omega
    obtain ⟨ba,bl,bc⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp code
    have codeA : (program base).CodeLoaded a.mem := by
      apply Crypto.ARM64.Imported.codeLoaded_iff.mpr
      refine ⟨ba,bl,?_⟩
      intro j hj
      have eq : a.mem.cells ((program base).base + BitVec.ofNat 64 j) =
          s.mem.cells ((program base).base + BitVec.ofNat 64 j) :=
        copied.frame _ (Nat.le_trans (by omega) (codeOutside j hj))
      simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, eq] using bc j hj
    have readAddress : a.readReg64 .x5 + a.readReg64 .x6 =
        s.readReg64 .x5 + BitVec.ofNat 64 n := by rw [ab, copied.index]
    have cell := copied.frame (s.readReg64 .x5 + BitVec.ofNat 64 n)
      (Nat.le_trans (by omega) (inputOutside n (by omega)))
    have readable : a.mem.canRead (a.readReg64 .x5 + a.readReg64 .x6) 1 = true := by
      rw [readAddress]
      simpa only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Arm64.Memory.perm,
        Arm64.Memory.isLazyFree, Nat.reduceAdd, List.range_succ, List.range_zero, List.nil_append,
        List.all_cons, List.all_nil, BitVec.add_zero, cell] using reads n (by omega)
    have step := copy_cycle base a codeA (copied.live.trans live) ap less
      (by simpa only [Arm64.State.spAligned, copied.sp])
      readable (by rw [copied.writable, copied.sp, copied.index]; exact writes n (by omega))
      (fun j hj => by
        rw [copied.sp, copied.index]
        exact Crypto.ARM64.Imported.byte128_outside s.sp _ ⟨n,by omega⟩ (codeOutside j hj))
    refine ⟨_, chain before step, rfl, ⟨copied.live, copied.sp, ?_, ?_, copied.fpsr, copied.vectors, copied.threadPointer, ?_, ?_, ?_, ?_⟩⟩
    · change a.readReg64 .x6 + 1 = _
      rw [copied.index, BitVec.ofNat_add]
      rfl
    · intro reg h6 h7
      exact (next_gpr base a reg h6 h7).trans (copied.gpr reg h6 h7)
    · intro p hp
      have ne : p ≠ s.sp + BitVec.ofNat 64 n := by
        intro eq
        rw [eq, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hp
        omega
      change (a.mem.write8 (a.sp + a.readReg64 .x6) (copiedByte a)).cells p = _
      rw [copied.sp, copied.index, cells_write8_outside _ _ _ _ ne]
      exact copied.frame p (by omega)
    · intro i hi
      change (a.mem.write8 (a.sp + a.readReg64 .x6) (copiedByte a)).read8 _ = _
      rw [copied.sp, copied.index]
      by_cases last : i = n
      · subst i
        rw [Crypto.ARM64.Imported.read8_write8, if_pos rfl, copiedByte, readAddress]
        simp only [Arm64.Memory.read8, cell]
      · rw [Crypto.ARM64.Imported.read8_write8, if_neg, copied.bytes i (by omega)]
        exact fun eq => last ((byte128_address_inj s.sp ⟨i,by omega⟩ ⟨n,by omega⟩).mp eq)
    · intro p w
      change (a.mem.write8 _ _).canWrite p w = _
      rw [canWrite_write8, copied.writable]
    · intro p w read
      exact canRead_write8 a.mem _ _ p w (copied.readable p w read)

theorem tail_copy_loaded (base : BitVec 64) (s : Arm64.State) (r : Nat) (small : r < 64)
    (code : (program base).CodeLoaded s.mem) (live : s.status = .Running) (pc : s.pc = base + 0x40)
    (rem : (s.readReg64 .x17).toNat = r) (index : s.readReg64 .x6 = 0#64)
    (align : s.spAligned = true)
    (reads : ∀ i, i < r → s.mem.canRead (s.readReg64 .x5 + BitVec.ofNat 64 i) 1 = true)
    (inputOutside : ∀ i, i < r → 128 ≤ (s.readReg64 .x5 + BitVec.ofNat 64 i - s.sp).toNat)
    (writes : ∀ i, i < r → s.mem.canWrite (s.sp + BitVec.ofNat 64 i) 1 = true)
    (codeOutside : ∀ j, j < (program base).code.length → 128 ≤ (base + BitVec.ofNat 64 j - s.sp).toNat) :
    ∃ out, ObservedExecution base s out ∧ out.pc = base + 0x58 ∧ TailCopied s out r := by
  obtain ⟨a, run, ap, copied⟩ := copy_prefix base s r r (by omega) small code live pc rem index
    align reads inputOutside writes codeOutside
  obtain ⟨ba,bl,bc⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp code
  have codeA : (program base).CodeLoaded a.mem := by
    apply Crypto.ARM64.Imported.codeLoaded_iff.mpr
    refine ⟨ba,bl,?_⟩
    intro j hj
    have eq : a.mem.cells ((program base).base + BitVec.ofNat 64 j) =
        s.mem.cells ((program base).base + BitVec.ofNat 64 j) :=
      copied.frame _ (Nat.le_trans (by omega) (codeOutside j hj))
    simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, eq] using bc j hj
  have exit := copy_gate base a codeA (copied.live.trans live) ap
  have stop : ¬ (a.readReg64 .x6).toNat < (a.readReg64 .x17).toNat := by
    rw [copied.gpr .x17 (by decide) (by decide), rem, copied.index, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨_, chain run exit, ?_, ⟨copied.live, copied.sp, copied.index, copied.gpr, copied.fpsr, copied.vectors, copied.threadPointer, copied.frame, copied.bytes, copied.writable, copied.readable⟩⟩
  simpa [copyGate, stop]


private theorem copy_gate_paired {base s t}
    (code : (program base).CodeLoaded s.mem) (code' : (program base).CodeLoaded t.mem)
    (live : s.status = .Running) (live' : t.status = .Running)
    (pc : s.pc = base + 0x40) (pc' : t.pc = base + 0x40)
    (sp : s.sp = t.sp) (index : s.readReg64 .x6 = t.readReg64 .x6)
    (rem : s.readReg64 .x17 = t.readReg64 .x17) :
    PairedExecution base s t (copyGate base s) (copyGate base t) := by
  let a := (compareState s).advancePC
  let a' := (compareState t).advancePC
  have evalHead : (program base).evalInst compare s = a := by
    change Arm64.execInstWithSvc Arm64.noSyscalls compare s = _
    simp [a, compareState, compare, Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg]
  have evalHead' : (program base).evalInst compare t = a' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls compare t = _
    simp [a', compareState, compare, Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg]
  have ap : a.pc = base + 0x44#64 := by change s.pc + 4 = _; simp [pc, BitVec.add_assoc]
  have ap' : a'.pc = base + 0x44#64 := by change t.pc + 4 = _; simp [pc', BitVec.add_assoc]
  have evalTail : (program base).evalInst exitCopy a = copyGate base s := by
    change Arm64.execInstWithSvc Arm64.noSyscalls exitCopy a = _
    by_cases h : (s.readReg64 .x6).toNat < (s.readReg64 .x17).toNat
    · have opposite := Nat.not_le.mpr h
      simp [a, compareState, copyGate, exitCopy, Arm64.execInstWithSvc, Arm64.ConditionHolds,
        Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC, carry64_sub_ge,
        h, opposite, pc, BitVec.add_assoc]
    · have ge := Nat.le_of_not_gt h
      simp [a, compareState, copyGate, exitCopy, Arm64.execInstWithSvc, Arm64.ConditionHolds,
        Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC, carry64_sub_ge,
        h, ge, pc, BitVec.add_assoc]
  have evalTail' : (program base).evalInst exitCopy a' = copyGate base t := by
    change Arm64.execInstWithSvc Arm64.noSyscalls exitCopy a' = _
    by_cases h : (t.readReg64 .x6).toNat < (t.readReg64 .x17).toNat
    · have opposite := Nat.not_le.mpr h
      simp [a', compareState, copyGate, exitCopy, Arm64.execInstWithSvc, Arm64.ConditionHolds,
        Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC, carry64_sub_ge,
        h, opposite, pc', BitVec.add_assoc]
    · have ge := Nat.le_of_not_gt h
      simp [a', compareState, copyGate, exitCopy, Arm64.execInstWithSvc, Arm64.ConditionHolds,
        Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC, carry64_sub_ge,
        h, ge, pc', BitVec.add_assoc]

  have head := loaded_instruction_paired (base := base) (i := compare) ⟨16,by decide⟩ code code'
    live live' pc pc' (by decide +kernel) rfl sp
    (by rw [evalHead,evalHead']; exact ap.trans ap'.symm) (by rw [evalHead,evalHead']; exact sp) rfl
  rw [evalHead,evalHead'] at head
  have tail := loaded_instruction_paired (base := base) (i := exitCopy) ⟨17,by decide⟩
    (show (program base).CodeLoaded a.mem from code) (show (program base).CodeLoaded a'.mem from code')
    live live' ap ap' (by decide +kernel) rfl sp
    (by rw [evalTail,evalTail']; simp [copyGate,Arm64.State.setPC,index,rem])
    (by rw [evalTail,evalTail']; exact sp) rfl
  rw [evalTail,evalTail'] at tail
  exact head.append tail

structure TailEntry (base : BitVec 64) (s : Arm64.State) (r : Nat) : Prop where
  code : (program base).CodeLoaded s.mem
  live : s.status = .Running
  pc : s.pc = base + 0x40
  rem : (s.readReg64 .x17).toNat = r
  index : s.readReg64 .x6 = 0#64
  align : s.spAligned = true
  reads : ∀ i, i < r → s.mem.canRead (s.readReg64 .x5 + BitVec.ofNat 64 i) 1 = true
  inputOutside : ∀ i, i < r → 128 ≤ (s.readReg64 .x5 + BitVec.ofNat 64 i - s.sp).toNat
  writes : ∀ i, i < r → s.mem.canWrite (s.sp + BitVec.ofNat 64 i) 1 = true
  codeOutside : ∀ j, j < (program base).code.length → 128 ≤ (base + BitVec.ofNat 64 j - s.sp).toNat

private structure CopyIteration (base : BitVec 64) (s : Arm64.State) : Prop where
  code : (program base).CodeLoaded s.mem
  live : s.status = .Running
  pc : s.pc = base + 0x40
  less : (s.readReg64 .x6).toNat < (s.readReg64 .x17).toNat
  align : s.spAligned = true
  readable : s.mem.canRead (s.readReg64 .x5 + s.readReg64 .x6) 1 = true
  writable : s.mem.canWrite (s.sp + s.readReg64 .x6) 1 = true
  frame : ∀ j, j < (program base).code.length → base + BitVec.ofNat 64 j ≠ s.sp + s.readReg64 .x6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem copy_cycle_paired {base s t}
    (l : CopyIteration base s) (r : CopyIteration base t)
    (sp : s.sp = t.sp) (index : s.readReg64 .x6 = t.readReg64 .x6)
    (rem : s.readReg64 .x17 = t.readReg64 .x17) (addr : s.readReg64 .x5 = t.readReg64 .x5) :
    PairedExecution base s t (copyNext base s) (copyNext base t) := by
  obtain ⟨code,live,pc,less,align,readable,writable,frame⟩ := l
  obtain ⟨code',live',pc',less',align',readable',writable',frame'⟩ := r
  let a := copyGate base s
  let b := (a.writeReg64 .x7 ((copiedByte s).zeroExtend 64)).advancePC
  let c := (b.setMem (s.mem.write8 (s.sp + s.readReg64 .x6) (copiedByte s))).advancePC
  let d := (c.writeReg64 .x6 (s.readReg64 .x6 + 1)).advancePC
  let a' := copyGate base t
  let b' := (a'.writeReg64 .x7 ((copiedByte t).zeroExtend 64)).advancePC
  let c' := (b'.setMem (t.mem.write8 (t.sp + t.readReg64 .x6) (copiedByte t))).advancePC
  let d' := (c'.writeReg64 .x6 (t.readReg64 .x6 + 1)).advancePC

  have gate := copy_gate_paired code code' live live' pc pc' sp index rem
  have ap : a.pc = base + 0x48#64 := by simp [a, copyGate, Arm64.State.setPC, less]
  have ap' : a'.pc = base + 0x48#64 := by simp [a', copyGate, Arm64.State.setPC, less']
  have eval1 : (program base).evalInst loadByte a = b := by
    change Arm64.execInstWithSvc Arm64.noSyscalls loadByte a = _
    have ax : a.mem.canRead (a.readReg64 .x5 + a.readReg64 .x6) 1 = true := readable
    simp [loadByte, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.extendVal, Arm64.MemWidth.bytes,
      Arm64.Memory.readSized, Arm64.State.writeReg, ax, b, copiedByte]
    rfl
  have eval1' : (program base).evalInst loadByte a' = b' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls loadByte a' = _
    have ax : a'.mem.canRead (a'.readReg64 .x5 + a'.readReg64 .x6) 1 = true := readable'
    simp [loadByte, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.extendVal, Arm64.MemWidth.bytes,
      Arm64.Memory.readSized, Arm64.State.writeReg, ax, b', copiedByte]
    rfl
  have bp : b.pc = base + 0x4c#64 := by change a.pc + 4 = _; simp [ap, BitVec.add_assoc]
  have bp' : b'.pc = base + 0x4c#64 := by change a'.pc + 4 = _; simp [ap', BitVec.add_assoc]
  have p1 := loaded_instruction_paired (base := base) (i := loadByte) ⟨18,by decide⟩
    (show (program base).CodeLoaded a.mem from code) (show (program base).CodeLoaded a'.mem from code')
    (show a.status = .Running from live) (show a'.status = .Running from live') ap ap'
    (by decide +kernel) rfl sp
    (by rw [eval1,eval1']; exact bp.trans bp'.symm) (by rw [eval1,eval1']; exact sp) (by
      have x5 : a.readReg64 .x5 = a'.readReg64 .x5 := addr
      have x6 : a.readReg64 .x6 = a'.readReg64 .x6 := index
      simp only [dataAccesses,Crypto.ARM64.Imported.dataAccesses,loadByte,Arm64.evalAddrMode,x5,x6])
  rw [eval1,eval1'] at p1
  have eval2 : (program base).evalInst storeByte b = c := by
    change Arm64.execInstWithSvc Arm64.noSyscalls storeByte b = _
    have bw : b.mem.canWrite (b.sp + b.readReg64 .x6) 1 = true := writable
    have ba : b.spAligned = true := align
    simp [storeByte, Arm64.execInstWithSvc, Arm64.execStr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.extendVal, Arm64.MemWidth.bytes,
      Arm64.Memory.writeSized, ba, bw, c]
    have value : b.readReg64 .x7 = (copiedByte s).zeroExtend 64 := rfl
    rw [value]
    change (b.setMem (s.mem.write8 _ (((copiedByte s).setWidth 64).setWidth 8))).advancePC = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), BitVec.setWidth_eq]
    rfl
  have eval2' : (program base).evalInst storeByte b' = c' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls storeByte b' = _
    have bw : b'.mem.canWrite (b'.sp + b'.readReg64 .x6) 1 = true := writable'
    have ba : b'.spAligned = true := align'
    simp [storeByte, Arm64.execInstWithSvc, Arm64.execStr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.extendVal, Arm64.MemWidth.bytes,
      Arm64.Memory.writeSized, ba, bw, c']
    have value : b'.readReg64 .x7 = (copiedByte t).zeroExtend 64 := rfl
    rw [value]
    change (b'.setMem (t.mem.write8 _ (((copiedByte t).setWidth 64).setWidth 8))).advancePC = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), BitVec.setWidth_eq]
    rfl
  have updated : (program base).CodeLoaded c.mem := by
    obtain ⟨ba, bl, bytes⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp code
    apply Crypto.ARM64.Imported.codeLoaded_iff.mpr
    refine ⟨ba,bl,?_⟩
    intro j hj
    have cell : c.mem.cells ((program base).base + BitVec.ofNat 64 j) =
        s.mem.cells ((program base).base + BitVec.ofNat 64 j) :=
      cells_write8_outside s.mem _ _ _ (frame j hj)
    simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, cell] using bytes j hj
  have updated' : (program base).CodeLoaded c'.mem := by
    obtain ⟨ba, bl, bytes⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp code'
    apply Crypto.ARM64.Imported.codeLoaded_iff.mpr
    refine ⟨ba,bl,?_⟩
    intro j hj
    have cell : c'.mem.cells ((program base).base + BitVec.ofNat 64 j) =
        t.mem.cells ((program base).base + BitVec.ofNat 64 j) :=
      cells_write8_outside t.mem _ _ _ (frame' j hj)
    simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, cell] using bytes j hj
  have cp : c.pc = base + 0x50#64 := by change b.pc + 4 = _; simp [bp, BitVec.add_assoc]
  have cp' : c'.pc = base + 0x50#64 := by change b'.pc + 4 = _; simp [bp', BitVec.add_assoc]
  have p2 := loaded_instruction_paired (base := base) (i := storeByte) ⟨19,by decide⟩
    (show (program base).CodeLoaded b.mem from code) (show (program base).CodeLoaded b'.mem from code')
    (show b.status = .Running from live) (show b'.status = .Running from live') bp bp'
    (by decide +kernel) rfl sp
    (by rw [eval2,eval2']; exact cp.trans cp'.symm) (by rw [eval2,eval2']; exact sp) (by
      have sp' : b.readReg64 .sp = b'.readReg64 .sp := sp
      have x6 : b.readReg64 .x6 = b'.readReg64 .x6 := index
      simp only [dataAccesses,Crypto.ARM64.Imported.dataAccesses,storeByte,Arm64.evalAddrMode,sp',x6])
  rw [eval2,eval2'] at p2
  have eval3 : (program base).evalInst incCopy c = d := by
    change Arm64.execInstWithSvc Arm64.noSyscalls incCopy c = _
    simp [incCopy, d, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add]
    rfl
  have eval3' : (program base).evalInst incCopy c' = d' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls incCopy c' = _
    simp [incCopy, d', Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add]
    rfl
  have dp : d.pc = base + 0x54#64 := by change c.pc + 4 = _; simp [cp, BitVec.add_assoc]
  have dp' : d'.pc = base + 0x54#64 := by change c'.pc + 4 = _; simp [cp', BitVec.add_assoc]
  have p3 := loaded_instruction_paired (base := base) (i := incCopy) ⟨20,by decide⟩
    (show (program base).CodeLoaded c.mem from updated) (show (program base).CodeLoaded c'.mem from updated')
    (show c.status = .Running from live) (show c'.status = .Running from live') cp cp'
    (by decide +kernel) rfl sp
    (by rw [eval3,eval3']; exact dp.trans dp'.symm) (by rw [eval3,eval3']; exact sp) rfl
  rw [eval3,eval3'] at p3
  have eval4 : (program base).evalInst repeatCopy d = copyNext base s := by
    change Arm64.execInstWithSvc Arm64.noSyscalls repeatCopy d = _
    simp only [repeatCopy, Arm64.execInstWithSvc, dp, BitVec.add_assoc]
    rfl
  have eval4' : (program base).evalInst repeatCopy d' = copyNext base t := by
    change Arm64.execInstWithSvc Arm64.noSyscalls repeatCopy d' = _
    simp only [repeatCopy, Arm64.execInstWithSvc, dp', BitVec.add_assoc]
    rfl
  have p4 := loaded_instruction_paired (base := base) (i := repeatCopy) ⟨21,by decide⟩
    (show (program base).CodeLoaded d.mem from updated) (show (program base).CodeLoaded d'.mem from updated')
    (show d.status = .Running from live) (show d'.status = .Running from live') dp dp'
    (by decide +kernel) rfl sp
    (by rw [eval4,eval4']; rfl) (by rw [eval4,eval4']; exact sp) rfl
  rw [eval4,eval4'] at p4
  exact gate.append (p1.append (p2.append (p3.append p4)))

private theorem advance_prefix {base s a r n}
    (entry : TailEntry base s r) (small : r < 64) (bound : n < r)
    (ap : a.pc = base + 0x40) (copied : TailCopied s a n) :
    CopyIteration base a ∧ TailCopied s (copyNext base a) (n+1) := by
  obtain ⟨code,live,pc,rem,index,align,reads,inputOutside,writes,codeOutside⟩ := entry
  have ab : a.readReg64 .x5 = s.readReg64 .x5 := copied.gpr _ (by decide) (by decide)
  have ar : (a.readReg64 .x17).toNat = r := by rw [copied.gpr _ (by decide) (by decide), rem]
  have ai : (a.readReg64 .x6).toNat = n := by
    rw [copied.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have less : (a.readReg64 .x6).toNat < (a.readReg64 .x17).toNat := by omega
  obtain ⟨ba,bl,bc⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp code
  have codeA : (program base).CodeLoaded a.mem := by
    apply Crypto.ARM64.Imported.codeLoaded_iff.mpr
    refine ⟨ba,bl,?_⟩
    intro j hj
    have eq : a.mem.cells ((program base).base + BitVec.ofNat 64 j) =
        s.mem.cells ((program base).base + BitVec.ofNat 64 j) :=
      copied.frame _ (Nat.le_trans (by omega) (codeOutside j hj))
    simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, eq] using bc j hj
  have readAddress : a.readReg64 .x5 + a.readReg64 .x6 =
      s.readReg64 .x5 + BitVec.ofNat 64 n := by rw [ab, copied.index]
  have cell := copied.frame (s.readReg64 .x5 + BitVec.ofNat 64 n)
    (Nat.le_trans (by omega) (inputOutside n (by omega)))
  have readable : a.mem.canRead (a.readReg64 .x5 + a.readReg64 .x6) 1 = true := by
    rw [readAddress]
    simpa only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Arm64.Memory.perm,
      Arm64.Memory.isLazyFree, Nat.reduceAdd, List.range_succ, List.range_zero, List.nil_append,
      List.all_cons, List.all_nil, BitVec.add_zero, cell] using reads n (by omega)
  refine ⟨⟨codeA,copied.live.trans live,ap,less, (by simpa only [Arm64.State.spAligned,copied.sp]),
    readable, (by rw [copied.writable,copied.sp,copied.index]; exact writes n (by omega)),?_⟩,?_⟩
  · intro j hj
    rw [copied.sp,copied.index]
    exact Crypto.ARM64.Imported.byte128_outside s.sp _ ⟨n,by omega⟩ (codeOutside j hj)
  ·
    refine ⟨copied.live, copied.sp, ?_, ?_, copied.fpsr, copied.vectors, copied.threadPointer, ?_, ?_, ?_, ?_⟩
    · change a.readReg64 .x6 + 1 = _
      rw [copied.index, BitVec.ofNat_add]
      rfl
    · intro reg h6 h7
      exact (next_gpr base a reg h6 h7).trans (copied.gpr reg h6 h7)
    · intro p hp
      have ne : p ≠ s.sp + BitVec.ofNat 64 n := by
        intro eq
        rw [eq, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hp
        omega
      change (a.mem.write8 (a.sp + a.readReg64 .x6) (copiedByte a)).cells p = _
      rw [copied.sp, copied.index, cells_write8_outside _ _ _ _ ne]
      exact copied.frame p (by omega)
    · intro i hi
      change (a.mem.write8 (a.sp + a.readReg64 .x6) (copiedByte a)).read8 _ = _
      rw [copied.sp, copied.index]
      by_cases last : i = n
      · subst i
        rw [Crypto.ARM64.Imported.read8_write8, if_pos rfl, copiedByte, readAddress]
        simp only [Arm64.Memory.read8, cell]
      · rw [Crypto.ARM64.Imported.read8_write8, if_neg, copied.bytes i (by omega)]
        exact fun eq => last ((byte128_address_inj s.sp ⟨i,by omega⟩ ⟨n,by omega⟩).mp eq)
    · intro p w
      change (a.mem.write8 _ _).canWrite p w = _
      rw [canWrite_write8, copied.writable]
    · intro p w read
      exact canRead_write8 a.mem _ _ p w (copied.readable p w read)

private theorem copy_prefix_paired {base s t r n} (bound : n ≤ r) (small : r < 64)
    (entry : TailEntry base s r) (entry' : TailEntry base t r)
    (sp : s.sp = t.sp) (src : s.readReg64 .x5 = t.readReg64 .x5) :
    ∃ out other, PairedExecution base s t out other ∧
      out.pc = base + 0x40 ∧ other.pc = base + 0x40 ∧ TailCopied s out n ∧ TailCopied t other n := by
  induction n with
  | zero =>
    have empty {u : Arm64.State} (h : TailEntry base u r) : TailCopied u u 0 :=
      ⟨rfl,rfl,h.index,fun _ _ _ => rfl,rfl,fun _ _ _ => rfl,rfl,fun _ _ => rfl,
        fun _ impossible => by omega,fun _ _ => rfl,fun _ _ x => x⟩
    exact ⟨s,t,.refl,entry.pc,entry'.pc,empty entry,empty entry'⟩
  | succ n ih =>
    obtain ⟨a,b,prior,pos,pos',l,r⟩ := ih (by omega)
    obtain ⟨one,next⟩ := advance_prefix entry small (by omega) pos l
    obtain ⟨two,next'⟩ := advance_prefix entry' small (by omega) pos' r
    have rem : a.readReg64 .x17 = b.readReg64 .x17 := by
      apply BitVec.eq_of_toNat_eq
      rw [l.gpr .x17 (by decide) (by decide),r.gpr .x17 (by decide) (by decide),entry.rem,entry'.rem]
    have step := copy_cycle_paired one two (l.sp.trans (sp.trans r.sp.symm)) (l.index.trans r.index.symm)
      rem (by rw [l.gpr .x5 (by decide) (by decide),r.gpr .x5 (by decide) (by decide),src])
    exact ⟨_,_,prior.append step,rfl,rfl,next,next'⟩

private theorem copy_finish {base s a r}
    (entry : TailEntry base s r) (small : r < 64) (ap : a.pc = base + 0x40)
    (copied : TailCopied s a r) :
    (program base).CodeLoaded a.mem ∧
    (copyGate base a).pc = base + 0x58 ∧ TailCopied s (copyGate base a) r := by
  obtain ⟨code,live,pc,rem,index,align,reads,inputOutside,writes,codeOutside⟩ := entry
  obtain ⟨ba,bl,bc⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp code
  have codeA : (program base).CodeLoaded a.mem := by
    apply Crypto.ARM64.Imported.codeLoaded_iff.mpr
    refine ⟨ba,bl,?_⟩
    intro j hj
    have eq : a.mem.cells ((program base).base + BitVec.ofNat 64 j) =
        s.mem.cells ((program base).base + BitVec.ofNat 64 j) :=
      copied.frame _ (Nat.le_trans (by omega) (codeOutside j hj))
    simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, eq] using bc j hj

  refine ⟨codeA,?_,⟨copied.live,copied.sp,copied.index,copied.gpr,copied.fpsr,copied.vectors,
    copied.threadPointer,copied.frame,copied.bytes,copied.writable,copied.readable⟩⟩
  have equal : (a.readReg64 .x6).toNat = (a.readReg64 .x17).toNat := by
    rw [copied.index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show r < 2^64 by omega),
      copied.gpr .x17 (by decide) (by decide),rem]
  simp [copyGate,Arm64.State.setPC,equal]

theorem tail_copy_paired {base s t r} (small : r < 64)
    (entry : TailEntry base s r) (entry' : TailEntry base t r)
    (sp : s.sp = t.sp) (src : s.readReg64 .x5 = t.readReg64 .x5) :
    ∃ out other, PairedExecution base s t out other ∧
      out.pc = base + 0x58 ∧ other.pc = base + 0x58 ∧ TailCopied s out r ∧ TailCopied t other r := by
  obtain ⟨a,b,prior,pa,pb,l,q⟩ := copy_prefix_paired (Nat.le_refl r) small entry entry' sp src
  obtain ⟨code,next,finished⟩ := copy_finish entry small pa l
  obtain ⟨code',next',finished'⟩ := copy_finish entry' small pb q
  have rem : a.readReg64 .x17 = b.readReg64 .x17 := by
    apply BitVec.eq_of_toNat_eq
    rw [l.gpr .x17 (by decide) (by decide),q.gpr .x17 (by decide) (by decide),entry.rem,entry'.rem]
  have pair := copy_gate_paired code code' (l.live.trans entry.live) (q.live.trans entry'.live)
    pa pb (l.sp.trans (sp.trans q.sp.symm)) (l.index.trans q.index.symm) rem
  exact ⟨_,_,prior.append pair,next,next',finished,finished'⟩

end Crypto.ARM64.SHA
