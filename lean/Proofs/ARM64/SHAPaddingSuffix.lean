import Proofs.ARM64.SHATailCopy

namespace Crypto.ARM64.SHA

open Crypto.ARM64.Imported (addWithCarry64_add carry64_cmp56 nonvolatile lengthOffset
  canWrite_write8 canWrite_write64 suffixMemory suffixMemory_byte suffixMemory_outside)

private def markValue : Arm64.Instr := .moveWide .W32 .MOVZ .x7 128 0
private def markStore : Arm64.Instr := .str .B8 .x7 (.RegOffset .sp .x17 .UXTX 0)
private def setPhase (v : BitVec 16) : Arm64.Instr := .moveWide .W64 .MOVZ .x6 v 0
private def compareRem : Arm64.Instr := .addSubImm .W64 .SUBS .xzr .x17 56 false
private def chooseSmall : Arm64.Instr := .bCond .CC 8
private def shiftLength : Arm64.Instr := .bitfield .W64 .UBFM .x7 .x15 61 60
private def reverseLength : Arm64.Instr := .dataProc1 .W64 .REV .x7 .x7
private def shiftPhase : Arm64.Instr := .bitfield .W64 .UBFM .x8 .x6 58 57
private def lengthAddr : Arm64.Instr := .addSubExt .W64 .ADD .x8 .sp .x8 .UXTX 0
private def lengthStore : Arm64.Instr := .str .X64 .x7 (.UnscaledOffset .x8 (-8))

def suffixView (s : Arm64.State) : Arm64.State := s.writeReg64 .x16 s.sp

private theorem code_after_mark (base : BitVec 64) (s : Arm64.State) (r : Nat) (small : r < 64)
    (code : (program base).CodeLoaded s.mem)
    (outside : ∀ j, j < (program base).code.length → 128 ≤ (base + BitVec.ofNat 64 j - s.sp).toNat) :
    (program base).CodeLoaded (s.mem.write8 (s.sp + BitVec.ofNat 64 r) 128) := by
  obtain ⟨ba,bl,bc⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp code
  apply Crypto.ARM64.Imported.codeLoaded_iff.mpr
  refine ⟨ba,bl,?_⟩
  intro j hj
  have cell := Crypto.ARM64.Imported.byte128_store_outside s.mem s.sp
    ((program base).base + BitVec.ofNat 64 j) ⟨r, by omega⟩ 128 (outside j hj)
  simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, cell] using bc j hj

private def selectedPhase (s : Arm64.State) : BitVec 64 :=
  if (s.readReg64 .x17).toNat < 56 then 1 else 2

private def selectState (base : BitVec 64) (s : Arm64.State) : Arm64.State :=
  let a := s.writeReg64 .x6 (selectedPhase s)
  let ps := (Arm64.AddWithCarry64 (s.readReg64 .x17) (~~~56#64) true).2
  (a.setPState ps).setPC (base + 0x70)

set_option maxRecDepth 8192 in
private theorem select_loaded (base : BitVec 64) (s : Arm64.State) (code : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 0x60) :
    ObservedExecution base s (selectState base s) := by
  let a := (s.writeReg64 .x6 1).advancePC
  let b := (a.setPState (Arm64.AddWithCarry64 (s.readReg64 .x17) (~~~56#64) true).2).advancePC
  have s1 := loaded_instruction base s ⟨24, by decide⟩ (setPhase 1) code live pc (by decide +kernel)
  have e1 : (program base).evalInst (setPhase 1) s = a := by change Arm64.execInstWithSvc _ _ _ = _; rfl
  rw [e1] at s1
  have ap : a.pc = base + 0x64#64 := by change s.pc + 4 = _; simp [pc, BitVec.add_assoc]
  have s2 := loaded_instruction base a ⟨25, by decide⟩ compareRem code live ap (by decide +kernel)
  have e2 : (program base).evalInst compareRem a = b := by
    change Arm64.execInstWithSvc Arm64.noSyscalls compareRem a = _
    simp [b, compareRem, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg]
    rfl
  rw [e2] at s2
  have bp : b.pc = base + 0x68#64 := by change a.pc + 4 = _; simp [ap, BitVec.add_assoc]
  have s3 := loaded_instruction base b ⟨26, by decide⟩ chooseSmall code live bp (by decide +kernel)
  by_cases h : (s.readReg64 .x17).toNat < 56
  · have nh : ¬56 ≤ (s.readReg64 .x17).toNat := by omega
    have e3 : (program base).evalInst chooseSmall b = selectState base s := by
      change Arm64.execInstWithSvc Arm64.noSyscalls chooseSmall b = _
      simp [a, b, selectState, selectedPhase, chooseSmall, Arm64.execInstWithSvc, Arm64.ConditionHolds,
        Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC, carry64_cmp56,
        show ~~~56#64 = 0xffffffffffffffc7#64 from rfl, h, nh, pc, BitVec.add_assoc]
    rw [e3] at s3
    exact chain s1 (chain s2 s3)
  · have nh : 56 ≤ (s.readReg64 .x17).toNat := by omega
    have e3 : (program base).evalInst chooseSmall b = b.advancePC := by
      change Arm64.execInstWithSvc Arm64.noSyscalls chooseSmall b = _
      simp [b, chooseSmall, Arm64.execInstWithSvc, Arm64.ConditionHolds, Arm64.State.advancePC,
        Arm64.State.setPState, carry64_cmp56, show ~~~56#64 = 0xffffffffffffffc7#64 from rfl, nh]
    rw [e3] at s3
    have post : b.advancePC.pc = base + 0x6c#64 := by change b.pc + 4 = _; simp [bp, BitVec.add_assoc]
    have s4 := loaded_instruction base b.advancePC ⟨27, by decide⟩ (setPhase 2) code live post (by decide +kernel)
    have e4 : (program base).evalInst (setPhase 2) b.advancePC = selectState base s := by
      change Arm64.execInstWithSvc Arm64.noSyscalls (setPhase 2) b.advancePC = _
      simp [a, b, selectState, selectedPhase, setPhase, Arm64.execInstWithSvc, Arm64.execMoveWide,
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.RegFile.write,
        Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC, h, pc, BitVec.add_assoc]
      funext i; by_cases hx : i = 6#5 <;> simp [hx]
    rw [e4] at s4
    exact chain s1 (chain s2 (chain s3 s4))

private def lengthState (base : BitVec 64) (s : Arm64.State) : Arm64.State :=
  let value := Arm64.rev64 (s.readReg64 .x15 <<< 3)
  let pointer := s.sp + (s.readReg64 .x6 <<< 6)
  let a := (s.writeReg64 .x7 value).writeReg64 .x8 pointer
  (a.setMem (s.mem.write64 (pointer - 8) value)).setPC (base + 0x84)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 650000 in
private theorem length_loaded (base : BitVec 64) (s : Arm64.State) (code : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 0x70)
    (writable : s.mem.canWrite (s.sp + (s.readReg64 .x6 <<< 6) - 8) 8 = true) :
    ObservedExecution base s (lengthState base s) := by
  let a := (s.writeReg64 .x7 (s.readReg64 .x15 <<< 3)).advancePC
  let b := (a.writeReg64 .x7 (Arm64.rev64 (s.readReg64 .x15 <<< 3))).advancePC
  let c := (b.writeReg64 .x8 (s.readReg64 .x6 <<< 6)).advancePC
  let d := (c.writeReg64 .x8 (s.sp + (s.readReg64 .x6 <<< 6))).advancePC
  have r1 := loaded_instruction base s ⟨28, by decide⟩ shiftLength code live pc (by decide +kernel)
  have e1 : (program base).evalInst shiftLength s = a := by
    change Arm64.execInstWithSvc Arm64.noSyscalls shiftLength s = _
    simp [a, shiftLength, Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.evalBitfield,
      Arm64.State.readReg, Arm64.State.writeReg]
    rfl
  rw [e1] at r1
  have ap : a.pc = base + 0x74#64 := by change s.pc + 4 = _; simp [pc, BitVec.add_assoc]
  have r2 := loaded_instruction base a ⟨29, by decide⟩ reverseLength code live ap (by decide +kernel)
  have e2 : (program base).evalInst reverseLength a = b := by rfl
  rw [e2] at r2
  have bp : b.pc = base + 0x78#64 := by change a.pc + 4 = _; simp [ap, BitVec.add_assoc]
  have r3 := loaded_instruction base b ⟨30, by decide⟩ shiftPhase code live bp (by decide +kernel)
  have e3 : (program base).evalInst shiftPhase b = c := by
    change Arm64.execInstWithSvc Arm64.noSyscalls shiftPhase b = _
    simp [c, shiftPhase, Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.evalBitfield,
      Arm64.State.readReg, Arm64.State.writeReg]
    rfl
  rw [e3] at r3
  have cp : c.pc = base + 0x7c#64 := by change b.pc + 4 = _; simp [bp, BitVec.add_assoc]
  have r4 := loaded_instruction base c ⟨31, by decide⟩ lengthAddr code live cp (by decide +kernel)
  have e4 : (program base).evalInst lengthAddr c = d := by
    change Arm64.execInstWithSvc Arm64.noSyscalls lengthAddr c = _
    simp [d, lengthAddr, Arm64.execInstWithSvc, Arm64.execAddSubExt, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.extendVal, addWithCarry64_add]
    rfl
  rw [e4] at r4
  have dp : d.pc = base + 0x80#64 := by change c.pc + 4 = _; simp [cp, BitVec.add_assoc]
  have r5 := loaded_instruction base d ⟨32, by decide⟩ lengthStore code live dp (by decide +kernel)
  have e5 : (program base).evalInst lengthStore d = lengthState base s := by
    change Arm64.execInstWithSvc Arm64.noSyscalls lengthStore d = _
    have dAddress : d.readReg64 .x8 = s.sp + (s.readReg64 .x6 <<< 6) := rfl
    have guard : d.mem.canWrite (d.readReg64 .x8 + -8) 8 = true := by
      rw [dAddress, ← BitVec.sub_eq_add_neg]
      exact writable
    simp only [lengthStore, Arm64.execInstWithSvc, Arm64.execStr, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
      Arm64.Memory.writeSized, guard, Bool.not_true, Bool.false_eq_true, if_false]
    have dMemory : d.mem = s.mem := rfl
    have dValue : d.readReg64 .x7 = Arm64.rev64 (s.readReg64 .x15 <<< 3) := rfl
    rw [dMemory, dAddress, dValue, ← BitVec.sub_eq_add_neg]
    simp [a, b, c, d, lengthState, Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.State.writeReg64, Arm64.RegFile.write, pc, BitVec.add_assoc]
    funext i
    by_cases h8 : i = 8#5 <;> by_cases h7 : i = 7#5 <;> simp [h8,h7]
  rw [e5] at r5
  exact chain r1 (chain r2 (chain r3 (chain r4 r5)))


structure SuffixReady (base : BitVec 64) (s out : Arm64.State) (r : Nat) : Prop where
  pc : out.pc = base + 0x84
  live : out.status = s.status
  stack : out.sp = s.sp
  dst : out.readReg64 .x1 = s.readReg64 .x1
  payload : out.readReg64 .x2 = s.readReg64 .x2
  blocks : out.readReg64 .x3 = s.readReg64 .x3
  phase : out.readReg64 .x6 = if r < 56 then 1#64 else 2#64
  mem : out.mem = suffixMemory (suffixView s) r
  fpsr : out.fpsr = s.fpsr
  vectors : PreservedVectors s out
  threadPointer : out.tpidrEl0 = s.tpidrEl0
  saved : nonvolatile out = nonvolatile s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem suffix_loaded (base : BitVec 64) (s : Arm64.State) (r : Nat)
    (code : (program base).CodeLoaded s.mem) (live : s.status = .Running) (pc : s.pc = base + 0x58)
    (rem : (s.readReg64 .x17).toNat = r) (small : r < 64) (align : s.spAligned = true)
    (markWrite : s.mem.canWrite (s.sp + BitVec.ofNat 64 r) 1 = true)
    (lengthWrite : s.mem.canWrite (s.sp + BitVec.ofNat 64 (lengthOffset r)) 8 = true)
    (outside : ∀ j, j < (program base).code.length → 128 ≤ (base + BitVec.ofNat 64 j - s.sp).toNat) :
    ∃ out, ObservedExecution base s out ∧ SuffixReady base s out r := by
  let a := (s.writeReg64 .x7 128).advancePC
  let b := (a.setMem (s.mem.write8 (s.sp + BitVec.ofNat 64 r) 128)).advancePC
  let c := selectState base b
  let d := lengthState base c
  have first := loaded_instruction base s ⟨22, by decide⟩ markValue code live pc (by decide +kernel)
  rw [show (program base).evalInst markValue s = a from rfl] at first
  have ap : a.pc = base + 0x5c#64 := by change s.pc + 4 = _; simp [pc, BitVec.add_assoc]
  have second := loaded_instruction base a ⟨23, by decide⟩ markStore code live ap (by decide +kernel)
  have aRem : a.readReg64 .x17 = BitVec.ofNat 64 r := by
    change s.readReg64 .x17 = _
    rw [← rem, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have mark : (program base).evalInst markStore a = b := by
    change Arm64.execInstWithSvc Arm64.noSyscalls markStore a = _
    have mWrite : a.mem.canWrite (a.sp + a.readReg64 .x17) 1 = true := by rw [aRem]; exact markWrite
    have aAlign : a.spAligned = true := align
    rw [aRem] at mWrite
    simp [b, markStore, Arm64.execInstWithSvc, Arm64.execStr, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.extendVal, Arm64.MemWidth.bytes,
      Arm64.Memory.writeSized, aAlign, mWrite, aRem]
    rfl
  rw [mark] at second
  have bp : b.pc = base + 0x60#64 := by change a.pc + 4 = _; simp [ap, BitVec.add_assoc]
  have codeB : (program base).CodeLoaded b.mem := code_after_mark base s r small code outside
  have phaseRun := select_loaded base b codeB live bp
  have cPhase : c.readReg64 .x6 = if r < 56 then 1#64 else 2#64 := by
    change selectedPhase b = _
    change (if (s.readReg64 .x17).toNat < 56 then 1 else 2) = _
    rw [rem]
    split <;> rfl
  have addr : c.sp + (c.readReg64 .x6 <<< 6) - 8 = s.sp + BitVec.ofNat 64 (lengthOffset r) := by
    rw [cPhase]
    change s.sp + ((if r < 56 then 1#64 else 2#64) <<< 6) - 8 = _
    unfold lengthOffset
    by_cases h : r < 56 <;>
      simp only [h, if_true, if_false, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
  have final := length_loaded base c codeB live rfl (by
    rw [addr]
    change (s.mem.write8 _ _).canWrite _ 8 = _
    rw [canWrite_write8]
    exact lengthWrite)
  refine ⟨d, chain first (chain second (chain phaseRun final)),
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, cPhase, ?_, rfl, (fun _ _ _ => rfl), rfl, ?_⟩⟩
  · change c.mem.write64 (c.sp + (c.readReg64 .x6 <<< 6) - 8) (Arm64.rev64 (c.readReg64 .x15 <<< 3)) = _
    rw [addr]
    rfl
  · have an : nonvolatile a = nonvolatile s := Crypto.ARM64.Imported.nv_write_gpr s 7#5 128 (by decide)
    have cn : nonvolatile c = nonvolatile b :=
      Crypto.ARM64.Imported.nv_write_gpr b 6#5 (selectedPhase b) (by decide)
    exact (Crypto.ARM64.Imported.nv_write_gpr (c.writeReg64 .x7 (Arm64.rev64 (c.readReg64 .x15 <<< 3)))
      8#5 (c.sp + (c.readReg64 .x6 <<< 6)) (by decide)).trans
      ((Crypto.ARM64.Imported.nv_write_gpr c 7#5 (Arm64.rev64 (c.readReg64 .x15 <<< 3)) (by decide)).trans
        (cn.trans an))

theorem suffix_readable (s : Arm64.State) (r : Nat) (p : BitVec 64) (w : Nat)
    (before : s.mem.canRead p w = true) : (suffixMemory (suffixView s) r).canRead p w = true := by
  unfold suffixMemory
  apply Crypto.ARM64.Imported.canRead_write64
  exact Crypto.ARM64.Imported.canRead_write8 _ _ _ _ _ before

theorem suffix_writable (s : Arm64.State) (r : Nat) (p : BitVec 64) (w : Nat) :
    (suffixMemory (suffixView s) r).canWrite p w = s.mem.canWrite p w := by
  unfold suffixMemory
  rw [canWrite_write64, canWrite_write8]
  rfl


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem select_paired {base s t}
    (code : (program base).CodeLoaded s.mem) (code' : (program base).CodeLoaded t.mem)
    (live : s.status = .Running) (live' : t.status = .Running)

    (pc : s.pc = base + 0x60) (pc' : t.pc = base + 0x60)
    (sp : s.sp = t.sp) (rem : s.readReg64 .x17 = t.readReg64 .x17) :
    PairedExecution base s t (selectState base s) (selectState base t) := by
  let a := (s.writeReg64 .x6 1).advancePC
  let b := (a.setPState (Arm64.AddWithCarry64 (s.readReg64 .x17) (~~~56#64) true).2).advancePC
  let a' := (t.writeReg64 .x6 1).advancePC
  let b' := (a'.setPState (Arm64.AddWithCarry64 (t.readReg64 .x17) (~~~56#64) true).2).advancePC
  have e1 : (program base).evalInst (setPhase 1) s = a := by change Arm64.execInstWithSvc _ _ _ = _; rfl
  have e1' : (program base).evalInst (setPhase 1) t = a' := by change Arm64.execInstWithSvc _ _ _ = _; rfl
  have ap : a.pc = base + 0x64#64 := by change s.pc + 4 = _; simp [pc, BitVec.add_assoc]
  have ap' : a'.pc = base + 0x64#64 := by change t.pc + 4 = _; simp [pc', BitVec.add_assoc]
  have first := loaded_instruction_paired (base := base) (i := (setPhase 1)) ⟨24,by decide⟩
    (show (program base).CodeLoaded (s).mem from code) (show (program base).CodeLoaded (t).mem from code')
    (show (s).status = .Running from live) (show (t).status = .Running from live') pc pc'
    (by decide +kernel) rfl sp
    (by rw [e1,e1']; exact ap.trans ap'.symm) (by rw [e1,e1']; exact sp) rfl
  rw [e1,e1'] at first
  have e2 : (program base).evalInst compareRem a = b := by
    change Arm64.execInstWithSvc Arm64.noSyscalls compareRem a = _
    simp [b, compareRem, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg]
    rfl
  have e2' : (program base).evalInst compareRem a' = b' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls compareRem a' = _
    simp [b', compareRem, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg]
    rfl
  have bp : b.pc = base + 0x68#64 := by change a.pc + 4 = _; simp [ap, BitVec.add_assoc]
  have bp' : b'.pc = base + 0x68#64 := by change a'.pc + 4 = _; simp [ap', BitVec.add_assoc]
  have second := loaded_instruction_paired (base := base) (i := compareRem) ⟨25,by decide⟩
    (show (program base).CodeLoaded (a).mem from code) (show (program base).CodeLoaded (a').mem from code')
    (show (a).status = .Running from live) (show (a').status = .Running from live') ap ap'
    (by decide +kernel) rfl sp
    (by rw [e2,e2']; exact bp.trans bp'.symm) (by rw [e2,e2']; exact sp) rfl
  rw [e2,e2'] at second
  by_cases h : (s.readReg64 .x17).toNat < 56
  · have h' : (t.readReg64 .x17).toNat < 56 := by rw [← rem]; exact h
    have nh : ¬56 ≤ (s.readReg64 .x17).toNat := by omega
    have nh' : ¬56 ≤ (t.readReg64 .x17).toNat := by omega
    have e3 : (program base).evalInst chooseSmall b = selectState base s := by
      change Arm64.execInstWithSvc Arm64.noSyscalls chooseSmall b = _
      simp [a, b, selectState, selectedPhase, chooseSmall, Arm64.execInstWithSvc, Arm64.ConditionHolds,
        Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC, carry64_cmp56,
        show ~~~56#64 = 0xffffffffffffffc7#64 from rfl, h, nh, pc, BitVec.add_assoc]
    have e3' : (program base).evalInst chooseSmall b' = selectState base t := by
      change Arm64.execInstWithSvc Arm64.noSyscalls chooseSmall b' = _
      simp [a', b', selectState, selectedPhase, chooseSmall, Arm64.execInstWithSvc, Arm64.ConditionHolds,
        Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC, carry64_cmp56,
        show ~~~56#64 = 0xffffffffffffffc7#64 from rfl, h', nh', pc', BitVec.add_assoc]
    have third := loaded_instruction_paired (base := base) (i := chooseSmall) ⟨26,by decide⟩
      (show (program base).CodeLoaded (b).mem from code) (show (program base).CodeLoaded (b').mem from code')
      (show (b).status = .Running from live) (show (b').status = .Running from live') bp bp'
      (by decide +kernel) rfl sp
      (by rw [e3,e3']; rfl) (by rw [e3,e3']; exact sp) rfl
    rw [e3,e3'] at third
    exact first.append (second.append third)
  · have h' : ¬ (t.readReg64 .x17).toNat < 56 := by rw [← rem]; exact h
    have nh : 56 ≤ (s.readReg64 .x17).toNat := by omega
    have nh' : 56 ≤ (t.readReg64 .x17).toNat := by omega
    have e3 : (program base).evalInst chooseSmall b = b.advancePC := by
      change Arm64.execInstWithSvc Arm64.noSyscalls chooseSmall b = _
      simp [b, chooseSmall, Arm64.execInstWithSvc, Arm64.ConditionHolds, Arm64.State.advancePC,
        Arm64.State.setPState, carry64_cmp56, show ~~~56#64 = 0xffffffffffffffc7#64 from rfl, nh]
    have e3' : (program base).evalInst chooseSmall b' = b'.advancePC := by
      change Arm64.execInstWithSvc Arm64.noSyscalls chooseSmall b' = _
      simp [b', chooseSmall, Arm64.execInstWithSvc, Arm64.ConditionHolds, Arm64.State.advancePC,
        Arm64.State.setPState, carry64_cmp56, show ~~~56#64 = 0xffffffffffffffc7#64 from rfl, nh']
    have post : b.advancePC.pc = base + 0x6c#64 := by change b.pc + 4 = _; simp [bp, BitVec.add_assoc]
    have post' : b'.advancePC.pc = base + 0x6c#64 := by change b'.pc + 4 = _; simp [bp', BitVec.add_assoc]
    have third := loaded_instruction_paired (base := base) (i := chooseSmall) ⟨26,by decide⟩
      (show (program base).CodeLoaded (b).mem from code) (show (program base).CodeLoaded (b').mem from code')
      (show (b).status = .Running from live) (show (b').status = .Running from live') bp bp'
      (by decide +kernel) rfl sp
      (by rw [e3,e3']; exact post.trans post'.symm) (by rw [e3,e3']; exact sp) rfl
    rw [e3,e3'] at third
    have e4 : (program base).evalInst (setPhase 2) b.advancePC = selectState base s := by
      change Arm64.execInstWithSvc Arm64.noSyscalls (setPhase 2) b.advancePC = _
      simp [a, b, selectState, selectedPhase, setPhase, Arm64.execInstWithSvc, Arm64.execMoveWide,
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.RegFile.write,
        Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC, h, pc, BitVec.add_assoc]
      funext i; by_cases hx : i = 6#5 <;> simp [hx]
    have e4' : (program base).evalInst (setPhase 2) b'.advancePC = selectState base t := by
      change Arm64.execInstWithSvc Arm64.noSyscalls (setPhase 2) b'.advancePC = _
      simp [a', b', selectState, selectedPhase, setPhase, Arm64.execInstWithSvc, Arm64.execMoveWide,
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.RegFile.write,
        Arm64.State.setPState, Arm64.State.setPC, Arm64.State.advancePC, h', pc', BitVec.add_assoc]
      funext i; by_cases hx : i = 6#5 <;> simp [hx]
    have fourth := loaded_instruction_paired (base := base) (i := (setPhase 2)) ⟨27,by decide⟩
      (show (program base).CodeLoaded (b.advancePC).mem from code) (show (program base).CodeLoaded (b'.advancePC).mem from code')
      (show (b.advancePC).status = .Running from live) (show (b'.advancePC).status = .Running from live') post post'
      (by decide +kernel) rfl sp
      (by rw [e4,e4']; rfl) (by rw [e4,e4']; exact sp) rfl
    rw [e4,e4'] at fourth
    exact first.append (second.append (third.append fourth))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem length_paired {base s t}
    (code : (program base).CodeLoaded s.mem) (code' : (program base).CodeLoaded t.mem)
    (live : s.status = .Running) (live' : t.status = .Running)

    (pc : s.pc = base + 0x70) (pc' : t.pc = base + 0x70)
    (writable : s.mem.canWrite (s.sp + (s.readReg64 .x6 <<< 6) - 8) 8 = true)
    (writable' : t.mem.canWrite (t.sp + (t.readReg64 .x6 <<< 6) - 8) 8 = true)
    (sp : s.sp = t.sp) (phase : s.readReg64 .x6 = t.readReg64 .x6) :
    PairedExecution base s t (lengthState base s) (lengthState base t) := by
  let a := (s.writeReg64 .x7 (s.readReg64 .x15 <<< 3)).advancePC
  let b := (a.writeReg64 .x7 (Arm64.rev64 (s.readReg64 .x15 <<< 3))).advancePC
  let c := (b.writeReg64 .x8 (s.readReg64 .x6 <<< 6)).advancePC
  let d := (c.writeReg64 .x8 (s.sp + (s.readReg64 .x6 <<< 6))).advancePC
  let a' := (t.writeReg64 .x7 (t.readReg64 .x15 <<< 3)).advancePC
  let b' := (a'.writeReg64 .x7 (Arm64.rev64 (t.readReg64 .x15 <<< 3))).advancePC
  let c' := (b'.writeReg64 .x8 (t.readReg64 .x6 <<< 6)).advancePC
  let d' := (c'.writeReg64 .x8 (t.sp + (t.readReg64 .x6 <<< 6))).advancePC
  have e1 : (program base).evalInst shiftLength s = a := by
    change Arm64.execInstWithSvc Arm64.noSyscalls shiftLength s = _
    simp [a, shiftLength, Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.evalBitfield,
      Arm64.State.readReg, Arm64.State.writeReg]
    rfl
  have e1' : (program base).evalInst shiftLength t = a' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls shiftLength t = _
    simp [a', shiftLength, Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.evalBitfield,
      Arm64.State.readReg, Arm64.State.writeReg]
    rfl
  have ap : a.pc = base + 0x74#64 := by change s.pc + 4 = _; simp [pc, BitVec.add_assoc]
  have ap' : a'.pc = base + 0x74#64 := by change t.pc + 4 = _; simp [pc', BitVec.add_assoc]
  have p1 := loaded_instruction_paired (base := base) (i := shiftLength) ⟨28,by decide⟩
    (show (program base).CodeLoaded (s).mem from code) (show (program base).CodeLoaded (t).mem from code')
    (show (s).status = .Running from live) (show (t).status = .Running from live') pc pc'
    (by decide +kernel) rfl sp
    (by rw [e1,e1']; exact ap.trans ap'.symm) (by rw [e1,e1']; exact sp) rfl
  rw [e1,e1'] at p1
  have e2 : (program base).evalInst reverseLength a = b := by rfl
  have e2' : (program base).evalInst reverseLength a' = b' := by rfl
  have bp : b.pc = base + 0x78#64 := by change a.pc + 4 = _; simp [ap, BitVec.add_assoc]
  have bp' : b'.pc = base + 0x78#64 := by change a'.pc + 4 = _; simp [ap', BitVec.add_assoc]
  have p2 := loaded_instruction_paired (base := base) (i := reverseLength) ⟨29,by decide⟩
    (show (program base).CodeLoaded (a).mem from code) (show (program base).CodeLoaded (a').mem from code')
    (show (a).status = .Running from live) (show (a').status = .Running from live') ap ap'
    (by decide +kernel) rfl sp
    (by rw [e2,e2']; exact bp.trans bp'.symm) (by rw [e2,e2']; exact sp) rfl
  rw [e2,e2'] at p2
  have e3 : (program base).evalInst shiftPhase b = c := by
    change Arm64.execInstWithSvc Arm64.noSyscalls shiftPhase b = _
    simp [c, shiftPhase, Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.evalBitfield,
      Arm64.State.readReg, Arm64.State.writeReg]
    rfl
  have e3' : (program base).evalInst shiftPhase b' = c' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls shiftPhase b' = _
    simp [c', shiftPhase, Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.evalBitfield,
      Arm64.State.readReg, Arm64.State.writeReg]
    rfl
  have cp : c.pc = base + 0x7c#64 := by change b.pc + 4 = _; simp [bp, BitVec.add_assoc]
  have cp' : c'.pc = base + 0x7c#64 := by change b'.pc + 4 = _; simp [bp', BitVec.add_assoc]
  have p3 := loaded_instruction_paired (base := base) (i := shiftPhase) ⟨30,by decide⟩
    (show (program base).CodeLoaded (b).mem from code) (show (program base).CodeLoaded (b').mem from code')
    (show (b).status = .Running from live) (show (b').status = .Running from live') bp bp'
    (by decide +kernel) rfl sp
    (by rw [e3,e3']; exact cp.trans cp'.symm) (by rw [e3,e3']; exact sp) rfl
  rw [e3,e3'] at p3
  have e4 : (program base).evalInst lengthAddr c = d := by
    change Arm64.execInstWithSvc Arm64.noSyscalls lengthAddr c = _
    simp [d, lengthAddr, Arm64.execInstWithSvc, Arm64.execAddSubExt, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.extendVal, addWithCarry64_add]
    rfl
  have e4' : (program base).evalInst lengthAddr c' = d' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls lengthAddr c' = _
    simp [d', lengthAddr, Arm64.execInstWithSvc, Arm64.execAddSubExt, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.extendVal, addWithCarry64_add]
    rfl
  have dp : d.pc = base + 0x80#64 := by change c.pc + 4 = _; simp [cp, BitVec.add_assoc]
  have dp' : d'.pc = base + 0x80#64 := by change c'.pc + 4 = _; simp [cp', BitVec.add_assoc]
  have p4 := loaded_instruction_paired (base := base) (i := lengthAddr) ⟨31,by decide⟩
    (show (program base).CodeLoaded (c).mem from code) (show (program base).CodeLoaded (c').mem from code')
    (show (c).status = .Running from live) (show (c').status = .Running from live') cp cp'
    (by decide +kernel) rfl sp
    (by rw [e4,e4']; exact dp.trans dp'.symm) (by rw [e4,e4']; exact sp) rfl
  rw [e4,e4'] at p4
  have e5 : (program base).evalInst lengthStore d = lengthState base s := by
    change Arm64.execInstWithSvc Arm64.noSyscalls lengthStore d = _
    have dAddress : d.readReg64 .x8 = s.sp + (s.readReg64 .x6 <<< 6) := rfl
    have guard : d.mem.canWrite (d.readReg64 .x8 + -8) 8 = true := by
      rw [dAddress, ← BitVec.sub_eq_add_neg]
      exact writable
    simp only [lengthStore, Arm64.execInstWithSvc, Arm64.execStr, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
      Arm64.Memory.writeSized, guard, Bool.not_true, Bool.false_eq_true, if_false]
    have dMemory : d.mem = s.mem := rfl
    have dValue : d.readReg64 .x7 = Arm64.rev64 (s.readReg64 .x15 <<< 3) := rfl
    rw [dMemory, dAddress, dValue, ← BitVec.sub_eq_add_neg]
    simp [a, b, c, d, lengthState, Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.State.writeReg64, Arm64.RegFile.write, pc, BitVec.add_assoc]
    funext i
    by_cases h8 : i = 8#5 <;> by_cases h7 : i = 7#5 <;> simp [h8,h7]
  have e5' : (program base).evalInst lengthStore d' = lengthState base t := by
    change Arm64.execInstWithSvc Arm64.noSyscalls lengthStore d' = _
    have dAddress : d'.readReg64 .x8 = t.sp + (t.readReg64 .x6 <<< 6) := rfl
    have guard : d'.mem.canWrite (d'.readReg64 .x8 + -8) 8 = true := by
      rw [dAddress, ← BitVec.sub_eq_add_neg]
      exact writable'
    simp only [lengthStore, Arm64.execInstWithSvc, Arm64.execStr, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
      Arm64.Memory.writeSized, guard, Bool.not_true, Bool.false_eq_true, if_false]
    have dMemory : d'.mem = t.mem := rfl
    have dValue : d'.readReg64 .x7 = Arm64.rev64 (t.readReg64 .x15 <<< 3) := rfl
    rw [dMemory, dAddress, dValue, ← BitVec.sub_eq_add_neg]
    simp [a', b', c', d', lengthState, Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.State.writeReg64, Arm64.RegFile.write, pc', BitVec.add_assoc]
    funext i
    by_cases h8 : i = 8#5 <;> by_cases h7 : i = 7#5 <;> simp [h8,h7]
  have p5 := loaded_instruction_paired (base := base) (i := lengthStore) ⟨32,by decide⟩
    (show (program base).CodeLoaded (d).mem from code) (show (program base).CodeLoaded (d').mem from code')
    (show (d).status = .Running from live) (show (d').status = .Running from live') dp dp'
    (by decide +kernel) rfl sp
    (by rw [e5,e5']; rfl) (by rw [e5,e5']; exact sp) (by
      have address : d.readReg64 .x8 = d'.readReg64 .x8 := by
        change s.sp + (s.readReg64 .x6 <<< 6) = t.sp + (t.readReg64 .x6 <<< 6)
        rw [sp,phase]
      simp only [dataAccesses,Crypto.ARM64.Imported.dataAccesses,lengthStore,Arm64.evalAddrMode,address])
  rw [e5,e5'] at p5
  exact p1.append (p2.append (p3.append (p4.append p5)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem suffix_paired {base s t r}
    (code : (program base).CodeLoaded s.mem) (code' : (program base).CodeLoaded t.mem)
    (live : s.status = .Running) (live' : t.status = .Running)

    (pc : s.pc = base + 0x58) (pc' : t.pc = base + 0x58)
    (rem : (s.readReg64 .x17).toNat = r) (rem' : (t.readReg64 .x17).toNat = r)
    (small : r < 64) (align : s.spAligned = true) (align' : t.spAligned = true)
    (markWrite : s.mem.canWrite (s.sp + BitVec.ofNat 64 r) 1 = true)
    (markWrite' : t.mem.canWrite (t.sp + BitVec.ofNat 64 r) 1 = true)
    (lengthWrite : s.mem.canWrite (s.sp + BitVec.ofNat 64 (lengthOffset r)) 8 = true)
    (lengthWrite' : t.mem.canWrite (t.sp + BitVec.ofNat 64 (lengthOffset r)) 8 = true)
    (outside : ∀ j, j < (program base).code.length → 128 ≤ (base + BitVec.ofNat 64 j - s.sp).toNat)
    (sp : s.sp = t.sp) :
    ∃ out other, PairedExecution base s t out other ∧ SuffixReady base s out r ∧ SuffixReady base t other r := by
  have outside' : ∀ j, j < (program base).code.length → 128 ≤ (base + BitVec.ofNat 64 j - t.sp).toNat := by rw [← sp]; exact outside
  let a := (s.writeReg64 .x7 128).advancePC
  let b := (a.setMem (s.mem.write8 (s.sp + BitVec.ofNat 64 r) 128)).advancePC
  let c := selectState base b
  let d := lengthState base c
  let a' := (t.writeReg64 .x7 128).advancePC
  let b' := (a'.setMem (t.mem.write8 (t.sp + BitVec.ofNat 64 r) 128)).advancePC
  let c' := selectState base b'
  let d' := lengthState base c'
  have value : (program base).evalInst markValue s = a := rfl
  have value' : (program base).evalInst markValue t = a' := rfl
  have ap : a.pc = base + 0x5c#64 := by change s.pc + 4 = _; simp [pc, BitVec.add_assoc]
  have ap' : a'.pc = base + 0x5c#64 := by change t.pc + 4 = _; simp [pc', BitVec.add_assoc]
  have first := loaded_instruction_paired (base := base) (i := markValue) ⟨22,by decide⟩
    (show (program base).CodeLoaded (s).mem from code) (show (program base).CodeLoaded (t).mem from code')
    (show (s).status = .Running from live) (show (t).status = .Running from live') pc pc'
    (by decide +kernel) rfl sp
    (by rw [value,value']; exact ap.trans ap'.symm) (by rw [value,value']; exact sp) rfl
  rw [value,value'] at first
  have aRem : a.readReg64 .x17 = BitVec.ofNat 64 r := by
    change s.readReg64 .x17 = _
    rw [← rem, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have mark : (program base).evalInst markStore a = b := by
    change Arm64.execInstWithSvc Arm64.noSyscalls markStore a = _
    have mWrite : a.mem.canWrite (a.sp + a.readReg64 .x17) 1 = true := by rw [aRem]; exact markWrite
    have aAlign : a.spAligned = true := align
    rw [aRem] at mWrite
    simp [b, markStore, Arm64.execInstWithSvc, Arm64.execStr, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.extendVal, Arm64.MemWidth.bytes,
      Arm64.Memory.writeSized, aAlign, mWrite, aRem]
    rfl
  have aRem' : a'.readReg64 .x17 = BitVec.ofNat 64 r := by
    change t.readReg64 .x17 = _
    rw [← rem', BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have mark' : (program base).evalInst markStore a' = b' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls markStore a' = _
    have mWrite : a'.mem.canWrite (a'.sp + a'.readReg64 .x17) 1 = true := by rw [aRem']; exact markWrite'
    have aAlign : a'.spAligned = true := align'
    rw [aRem'] at mWrite
    simp [b', markStore, Arm64.execInstWithSvc, Arm64.execStr, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.extendVal, Arm64.MemWidth.bytes,
      Arm64.Memory.writeSized, aAlign, mWrite, aRem']
    rfl
  have bp : b.pc = base + 0x60#64 := by change a.pc + 4 = _; simp [ap, BitVec.add_assoc]
  have bp' : b'.pc = base + 0x60#64 := by change a'.pc + 4 = _; simp [ap', BitVec.add_assoc]
  have second := loaded_instruction_paired (base := base) (i := markStore) ⟨23,by decide⟩
    (show (program base).CodeLoaded (a).mem from code) (show (program base).CodeLoaded (a').mem from code')
    (show (a).status = .Running from live) (show (a').status = .Running from live') ap ap'
    (by decide +kernel) rfl sp
    (by rw [mark,mark']; exact bp.trans bp'.symm) (by rw [mark,mark']; exact sp) (by
      have stack : a.readReg64 .sp = a'.readReg64 .sp := sp
      simp only [dataAccesses,Crypto.ARM64.Imported.dataAccesses,markStore,Arm64.evalAddrMode,stack,aRem,aRem'])
  rw [mark,mark'] at second
  have codeB : (program base).CodeLoaded b.mem := code_after_mark base s r small code outside
  have codeB' : (program base).CodeLoaded b'.mem := code_after_mark base t r small code' outside'

  have remSame : b.readReg64 .x17 = b'.readReg64 .x17 := aRem.trans aRem'.symm
  have select := select_paired codeB codeB' live live' bp bp' sp remSame
  have cPhase : c.readReg64 .x6 = if r < 56 then 1#64 else 2#64 := by
    change selectedPhase b = _
    change (if (s.readReg64 .x17).toNat < 56 then 1 else 2) = _
    rw [rem]
    split <;> rfl
  have addr : c.sp + (c.readReg64 .x6 <<< 6) - 8 = s.sp + BitVec.ofNat 64 (lengthOffset r) := by
    rw [cPhase]
    change s.sp + ((if r < 56 then 1#64 else 2#64) <<< 6) - 8 = _
    unfold lengthOffset
    by_cases h : r < 56 <;>
      simp only [h, if_true, if_false, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
  have cPhase' : c'.readReg64 .x6 = if r < 56 then 1#64 else 2#64 := by
    change selectedPhase b' = _
    change (if (t.readReg64 .x17).toNat < 56 then 1 else 2) = _
    rw [rem']
    split <;> rfl
  have addr' : c'.sp + (c'.readReg64 .x6 <<< 6) - 8 = t.sp + BitVec.ofNat 64 (lengthOffset r) := by
    rw [cPhase']
    change t.sp + ((if r < 56 then 1#64 else 2#64) <<< 6) - 8 = _
    unfold lengthOffset
    by_cases h : r < 56 <;>
      simp only [h, if_true, if_false, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
  have lWrite : c.mem.canWrite (c.sp + (c.readReg64 .x6 <<< 6) - 8) 8 = true := by
    rw [addr]
    change (s.mem.write8 _ _).canWrite _ 8 = _
    rw [canWrite_write8]
    exact lengthWrite
  have rWrite : c'.mem.canWrite (c'.sp + (c'.readReg64 .x6 <<< 6) - 8) 8 = true := by
    rw [addr']
    change (t.mem.write8 _ _).canWrite _ 8 = _
    rw [canWrite_write8]
    exact lengthWrite'
  have final := length_paired (s := c) (t := c') codeB codeB' live live' rfl rfl lWrite rWrite sp (cPhase.trans cPhase'.symm)
  have leftReady : SuffixReady base s d r := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, cPhase, ?_, rfl, (fun _ _ _ => rfl), rfl, ?_⟩
    · change c.mem.write64 (c.sp + (c.readReg64 .x6 <<< 6) - 8) (Arm64.rev64 (c.readReg64 .x15 <<< 3)) = _
      rw [addr]
      rfl
    · have an : nonvolatile a = nonvolatile s := Crypto.ARM64.Imported.nv_write_gpr s 7#5 128 (by decide)
      have cn : nonvolatile c = nonvolatile b :=
        Crypto.ARM64.Imported.nv_write_gpr b 6#5 (selectedPhase b) (by decide)
      exact (Crypto.ARM64.Imported.nv_write_gpr (c.writeReg64 .x7 (Arm64.rev64 (c.readReg64 .x15 <<< 3)))
        8#5 (c.sp + (c.readReg64 .x6 <<< 6)) (by decide)).trans
        ((Crypto.ARM64.Imported.nv_write_gpr c 7#5 (Arm64.rev64 (c.readReg64 .x15 <<< 3)) (by decide)).trans
          (cn.trans an))
  have rightReady : SuffixReady base t d' r := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, cPhase', ?_, rfl, (fun _ _ _ => rfl), rfl, ?_⟩
    · change c'.mem.write64 (c'.sp + (c'.readReg64 .x6 <<< 6) - 8) (Arm64.rev64 (c'.readReg64 .x15 <<< 3)) = _
      rw [addr']
      rfl
    · have an : nonvolatile a' = nonvolatile t := Crypto.ARM64.Imported.nv_write_gpr t 7#5 128 (by decide)
      have cn : nonvolatile c' = nonvolatile b' :=
        Crypto.ARM64.Imported.nv_write_gpr b' 6#5 (selectedPhase b') (by decide)
      exact (Crypto.ARM64.Imported.nv_write_gpr (c'.writeReg64 .x7 (Arm64.rev64 (c'.readReg64 .x15 <<< 3)))
        8#5 (c'.sp + (c'.readReg64 .x6 <<< 6)) (by decide)).trans
        ((Crypto.ARM64.Imported.nv_write_gpr c' 7#5 (Arm64.rev64 (c'.readReg64 .x15 <<< 3)) (by decide)).trans
          (cn.trans an))
  exact ⟨_,_,first.append (second.append (select.append final)),leftReady,rightReady⟩

end Crypto.ARM64.SHA
