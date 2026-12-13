import Proofs.X86_64.SHATailCopy
import Proofs.X86_64.PaddingBytes

namespace Crypto.X86_64.SHA
open X86
open Crypto.ARM64.Imported (lengthOffset)

private def marker : Instr := ⟨.mov .b (.mem {base := some .rsp,index := some .r9,disp := 0}) (.imm (-128)),5⟩
private def setSmall (n : Val) : Instr := ⟨.mov .d (.reg .rax) (.imm n),5⟩
private def cmpRem : Instr := ⟨.bin .cmp .q (.reg .r9) (.imm 56),4⟩
private def skipTwo : Instr := ⟨.jcc .b 5,2⟩
private def bitLength : LengthCode := [(.mov .r11 .rax,3),(.shl6 .rax,4),(.shl3 .rcx,4),(.swap .rcx,3)]
private def saveBits : Instr := ⟨.mov .q (.mem {base := some .rsp,index := some .rax,disp := (-8)}) (.reg .rcx),5⟩

private theorem suffix_bytes :
    decodeAt image 0x73 = some marker ∧ decodeAt image 0x78 = some (setSmall 1) ∧
    decodeAt image 0x7d = some cmpRem ∧ decodeAt image 0x81 = some skipTwo ∧
    decodeAt image 0x83 = some (setSmall 2) ∧
    (straightOffsets 0x88 (lengthInstrs bitLength)).mapM (decodeAt image) =
      some (lengthInstrs bitLength) ∧ decodeAt image 0x96 = some saveBits := by decide +kernel

private theorem marker_step (s : Cpu) (live : s.ms = none) :
    X86.step marker s = {s with mem := s.mem.write (padBase s+s.regs.get .r9) 128, rip := s.rip+5} := by
  simp [marker,X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,
    Cpu.writeMem,Cpu.setRip,Ea.addr,Ea.offset,Scale.toVal,Mem.writeSize,Size.bytes,Mem.writeN,padBase]
  rfl

private theorem small_step (s : Cpu) (n : Val) (live : s.ms = none) :
    X86.step (setSmall n) s = {s with regs := s.regs.set .rax ((n.setWidth 32).setWidth 64), rip := s.rip+5} := by
  simp [setSmall,X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,
    Cpu.setReg,Cpu.setRip,Value.writeView,trunc32]

private theorem cmp_step (s : Cpu) (live : s.ms = none) :
    X86.step cmpRem s = {s with flags := Flags.sub .q (s.regs.get .r9) 56 s.flags, rip := s.rip+4} := by
  simp [cmpRem,X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip]

def padBlocks (r : Nat) : Nat := if r < 56 then 1 else 2

private def chooseCode (r : Nat) : List Instr :=
  [setSmall 1, cmpRem, skipTwo] ++ if r < 56 then [] else [setSmall 2]

set_option maxRecDepth 8192 in
private theorem select_count (base : Val) (s : Cpu) (live : s.stopped = false)
    (pc : s.rip = base + 0x78) (loaded : ImageLoaded base s) (valid : canonical (base + 0x88) = true) :
    let r := (s.regs.get .r9).toNat
    ∃ out, LoadedSteps base (chooseCode r) s out ∧ out.stopped = false ∧
      out.rip = base + 0x88 ∧ out.mem = s.mem ∧ out.regs = s.regs.set .rax (BitVec.ofNat 64 (padBlocks r)) := by
  let a := X86.step (setSmall 1) s
  let b := X86.step cmpRem a
  let c := X86.step skipTwo b
  have r1 := loadedOne base s (setSmall 1) 0x78 loaded live pc (by decide) (by decide) suffix_bytes.2.1
  have aeq := small_step s 1 (noError s live)
  have ao : a.stopped = false := by show (X86.step (setSmall 1) s).stopped = _; rw [aeq]; exact live
  have am : a.mem = s.mem := by simp [a, aeq]
  have ap : a.rip = base + 0x7d := by simp [a, aeq, pc, BitVec.add_assoc]
  have ac : ImageLoaded base a := by intro j hj; rw [am]; exact loaded j hj
  have r2 := loadedOne base a cmpRem 0x7d ac ao ap (by decide) (by decide) suffix_bytes.2.2.1
  have beq := cmp_step a (noError a ao)
  have bo : b.stopped = false := by show (X86.step cmpRem a).stopped = _; rw [beq]; exact ao
  have bm : b.mem = s.mem := by simp [b, beq, am]
  have bp : b.rip = base + 0x81 := by simp [b, beq, ap, BitVec.add_assoc]
  have bc : ImageLoaded base b := by intro j hj; rw [bm]; exact loaded j hj
  have r3 := loadedOne base b skipTwo 0x81 bc bo bp (by decide) (by decide) suffix_bytes.2.2.2.1
  have branch : c = _ := branch_run b .b 2 5 (noError b bo) (by simpa [bp, BitVec.add_assoc] using valid)
  have co : c.stopped = false := by rw [branch]; exact bo
  have cm : c.mem = s.mem := by rw [branch]; exact bm
  have cr : c.regs = s.regs.set .rax 1 := by rw [branch]; simp [b, beq, a, aeq]
  have cp : c.rip = if (s.regs.get .r9).toNat < 56 then base + 0x88 else base + 0x83 := by
    rw [branch]
    by_cases h : (s.regs.get .r9).toNat < 56 <;>
      simp [b, beq, a, aeq, Cc.eval, Flags.sub, Flags.subCF, Value.uval, h, Regs.get_set_ne, pc, BitVec.add_assoc]
  by_cases h : (s.regs.get .r9).toNat < 56
  · exact ⟨c, by simpa [chooseCode,h] using r1.append (r2.append r3),
      co, by simpa [h] using cp, cm, by simpa [padBlocks,h] using cr⟩
  · have cpc : c.rip = base + 0x83 := by simpa [h] using cp
    have cc : ImageLoaded base c := by intro j hj; rw [cm]; exact loaded j hj
    have r4 := loadedOne base c (setSmall 2) 0x83 cc co cpc (by decide) (by decide) suffix_bytes.2.2.2.2.1
    refine ⟨_, by simpa [chooseCode,h] using r1.append (r2.append (r3.append r4)), ?_, ?_, ?_, ?_⟩
    · rw [small_step _ _ (noError c co)]; exact co
    · rw [small_step _ _ (noError c co)]; simp [cpc, BitVec.add_assoc]
    · rw [small_step _ _ (noError c co)]; exact cm
    · rw [small_step _ _ (noError c co)]; simp [cr, Regs.set, padBlocks, h]

private theorem bits_step (s : Cpu) (live : s.ms = none) :
    X86.step saveBits s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp+s.regs.get .rax - 8) (s.regs.get .rcx), rip := s.rip+5} := by
  simp [saveBits,X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,
    Cpu.getReg,Cpu.writeMem,Cpu.setRip,Ea.addr,Ea.offset,Scale.toVal,BitVec.sub_eq_add_neg]

def markedMemory (s : Cpu) (r : Nat) := s.mem.write (padBase s+BitVec.ofNat 64 r) 128

def suffixMemory (s : Cpu) (r : Nat) :=
  (markedMemory s r).writeSize .q (padBase s+BitVec.ofNat 64 (lengthOffset r)) (Value.bswap .q (s.regs.get .rcx <<< 3))



def suffixCode (r : Nat) :=
  [marker] ++ chooseCode r ++ lengthInstrs bitLength ++ [saveBits]

theorem suffixCode_cases (r : Nat) : suffixCode r = if r < 56 then suffixCode 0 else suffixCode 56 := by
  by_cases h : r < 56 <;> simp [suffixCode, chooseCode, h]

def ShouldPreserve (r : GPR) : Prop :=
  r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15

structure SuffixState (base : Val) (s out : Cpu) (r : Nat) : Prop where
  live : out.stopped = false
  pc : out.rip = base + 0x9b
  stack : out.regs.get .rsp = s.regs.get .rsp
  dst : out.regs.get .rsi = s.regs.get .rsi
  payload : out.regs.get .rdx = s.regs.get .rdx
  blocks : out.regs.get .r8 = s.regs.get .r8
  padding : out.regs.get .r11 = BitVec.ofNat 64 (padBlocks r)
  index : out.regs.get .rax = BitVec.ofNat 64 (64 * padBlocks r)
  saved : ∀ reg, ShouldPreserve reg → out.regs.get reg = s.regs.get reg
  mem : out.mem = suffixMemory s r

set_option maxRecDepth 8192 in
theorem padding_suffix_loaded (base : Val) (s : Cpu) (r : Nat) (live : s.stopped = false)
    (pc : s.rip = base + 0x73) (loaded : ImageLoaded base s) (length : (s.regs.get .r9).toNat = r)
    (small : r < 64) (valid : canonical (base + 0x88) = true)
    (sep : ∀ j, j < image.size → 128 ≤ (base + BitVec.ofNat 64 j - s.regs.get .rsp).toNat) :
    ∃ out, LoadedSteps base (suffixCode r) s out ∧ SuffixState base s out r := by
  let a := X86.step marker s
  have first := loadedOne base s marker 0x73 loaded live pc (by decide) (by decide) suffix_bytes.1
  have av : s.regs.get .r9 = BitVec.ofNat 64 r := by rw [← length]; simp
  have astep := marker_step s (noError s live)
  have am : a.mem = markedMemory s r := by simp [a, astep, markedMemory, av]
  have aok : a.stopped = false := by show (X86.step marker s).stopped = _; rw [astep]; exact live
  have ar : a.regs = s.regs := by rw [show a = _ from astep]
  have ap : a.rip = base + 0x78 := by simp [a, astep, pc, BitVec.add_assoc]
  have codeA : ImageLoaded base a := by
    intro j hj
    rw [am, markedMemory, Mem.read_write_ne, loaded _ hj]
    intro eq
    have h := sep j hj
    rw [eq, padBase, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at h
    omega
  obtain ⟨b, choose, bok, bp, bm, br⟩ := select_count base a aok ap codeA valid
  simp only [ar, length] at choose br
  have codeB : ImageLoaded base b := by intro j hj; rw [bm]; exact codeA j hj
  have lengths : ∀ p ∈ bitLength, 0 < p.2 := by
    intro p member
    exact of_decide_eq_true (List.all_eq_true.mp
      (show bitLength.all (fun p => decide (0 < p.2)) = true by decide) p member)
  obtain ⟨c, calcRun, cok, cp, cm, cr⟩ := length_fragment base bitLength 0x88 b bok codeB bp
    lengths (by decide) suffix_bytes.2.2.2.2.2.1
  have codeC : ImageLoaded base c := by intro j hj; rw [cm]; exact codeB j hj
  have cpc : c.rip = base + 0x96 := cp
  have last := loadedOne base c saveBits 0x96 codeC cok cpc (by decide) (by decide) suffix_bytes.2.2.2.2.2.2
  have stored : s.regs.get .rsp + (BitVec.ofNat 64 (padBlocks r) <<< 6) - 8 =
      padBase s + BitVec.ofNat 64 (lengthOffset r) := by
    by_cases h : r < 56 <;> simp [padBase, padBlocks, lengthOffset, h, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have count : c.regs.get .rax = BitVec.ofNat 64 (padBlocks r) <<< 6 := by
    simp [cr, lengthRegs, bitLength, LengthOp.eval, br, Regs.get_set_ne]
  have cStack : c.regs.get .rsp = s.regs.get .rsp := by
    simp [cr, lengthRegs, bitLength, LengthOp.eval, br, Regs.get_set_ne]
  have cValue : c.regs.get .rcx = Value.bswap .q (s.regs.get .rcx <<< 3) := by
    simp [cr, lengthRegs, bitLength, LengthOp.eval, br, Regs.get_set_ne]
  refine ⟨_, by simpa only [suffixCode, List.append_assoc] using first.append (choose.append (calcRun.append last)), ?_⟩
  rw [bits_step c (noError c cok)]
  refine ⟨cok, by simp [cpc, BitVec.add_assoc], cStack, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp [cr, lengthRegs, bitLength, LengthOp.eval, br, Regs.get_set_ne]; done)
  · rw [count]
    by_cases h : r < 56 <;> simp [padBlocks,h] <;> decide +kernel
  · intro reg saved
    rcases saved with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [cr, lengthRegs, bitLength, LengthOp.eval, br, Regs.get_set_ne]
  · rw [cStack, count, stored, cValue, cm, bm, am]
    rfl

theorem suffix_frame (s : Cpu) (r : Nat) (small : r < 64) (p : Val)
    (outside : 128 ≤ (p-padBase s).toNat) :
    (suffixMemory s r).read p = s.mem.read p := by
  have len := Crypto.ARM64.Imported.lengthOffset_bounds r small
  have marker : p ≠ padBase s+BitVec.ofNat 64 r := by
    intro e
    rw [e,Crypto.ARM64.Imported.address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at outside
    omega
  rw [suffixMemory,counter_frame _ _ _ _ (Crypto.ARM64.Imported.region_store_delta _ _ _ 128 8 len.2 outside),
    markedMemory,Mem.read_write_ne _ _ _ _ marker]

theorem suffix_byte (s : Cpu) (r : Nat) (small : r < 64) (i : Fin 128) :
    (suffixMemory s r).read (padBase s+BitVec.ofNat 64 i.val) =
      if lengthOffset r ≤ i.val ∧ i.val < lengthOffset r + 8 then
        (s.regs.get .rcx <<< 3).extractLsb' (8*(7-(i.val-lengthOffset r))) 8
      else if i.val = r then 128 else s.mem.read (padBase s+BitVec.ofNat 64 i.val) := by
  have len := Crypto.ARM64.Imported.lengthOffset_bounds r small
  by_cases inside : lengthOffset r ≤ i.val ∧ i.val < lengthOffset r+8
  · rw [if_pos inside]
    let k : Fin 8 := ⟨i.val-lengthOffset r,by omega⟩
    have addr : padBase s+BitVec.ofNat 64 i.val = (padBase s+BitVec.ofNat 64 (lengthOffset r))+BitVec.ofNat 64 k.val := by
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact congrArg _ (congrArg (BitVec.ofNat 64) (by dsimp [k]; omega))
    rw [suffixMemory,← byteView_read,byteView_write64,addr,Crypto.ARM64.Imported.write64_byte,bswap64]
    exact Crypto.ARM64.Imported.rev64_byte _ k
  · have unchanged : ∀ b : Fin 8, padBase s+BitVec.ofNat 64 i.val ≠
        (padBase s+BitVec.ofNat 64 (lengthOffset r))+BitVec.ofNat 64 b.val := by
      intro b eq
      rw [BitVec.add_assoc,← BitVec.ofNat_add] at eq
      have eq' := (Crypto.ARM64.Imported.byte128_address_inj (padBase s) i
        ⟨lengthOffset r+b.val,by have := b.isLt; omega⟩).mp eq
      change i.val = lengthOffset r+b.val at eq'
      have := b.isLt
      omega
    rw [if_neg inside,suffixMemory,← byteView_read,byteView_write64,Crypto.ARM64.Imported.read8_write64_outside_ne _ _ _ _ unchanged,
      byteView_read]
    · rw [markedMemory]
      by_cases e : i.val = r
      · rw [if_pos e,e,Mem.read_write_same]
      · rw [if_neg e,Mem.read_write_ne]
        exact fun eq => e ((Crypto.ARM64.Imported.byte128_address_inj _ i ⟨r,by omega⟩).mp eq)

theorem suffix_data_footprint {base s out events r}
    (run : ObservedSteps base (suffixCode r) s out events)
    (pc : s.rip = base + 0x73) (loaded : ImageLoaded base s) (length : (s.regs.get .r9).toNat = r)
    (small : r < 64) (valid : canonical (base + 0x88) = true)
    (sep : ∀ j, j < image.size → 128 ≤ (base + BitVec.ofNat 64 j - s.regs.get .rsp).toNat) :
    BoundedAccesses (fun _ => False) (Span (s.regs.get .rsp) 128) events := by
  simp only [suffixCode, List.append_assoc] at run
  obtain ⟨a,sa,more,rfl,mark,rest⟩ := run.splitAt
  obtain ⟨b,sb,more,rfl,choose,rest⟩ := rest.splitAt
  obtain ⟨c,sc,sd,rfl,counting,save⟩ := rest.splitAt
  have av : s.regs.get .r9 = BitVec.ofNat 64 r := by rw [← length]; simp
  have aStep : a = {s with mem := markedMemory s r, rip := s.rip + 5} := by
    cases mark with
    | step fetched loaded _ terminal =>
      cases terminal
      obtain ⟨live,ran⟩ := ObservedSteps.exec_of_loaded fetched loaded
      rw [← ran, marker_step s (noError s live), av]
      rfl
  have aLive : a.stopped = false := by
    cases mark with
    | step fetched loaded _ terminal =>
      cases terminal
      obtain ⟨live,_⟩ := ObservedSteps.exec_of_loaded fetched loaded
      rw [aStep]
      exact live
  have aPC : a.rip = base + 0x78 := by simp [aStep, pc, BitVec.add_assoc]
  have codeA : ImageLoaded base a := by
    intro j hj
    rw [aStep]
    change (markedMemory s r).read _ = _
    rw [markedMemory, Mem.read_write_ne, loaded _ hj]
    intro eq
    have h := sep j hj
    rw [eq, padBase, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)] at h
    omega
  obtain ⟨computed, route, bLive, bPC, bMem, bRegs⟩ := select_count base a aLive aPC codeA valid
  have aLength : (a.regs.get .r9).toNat = r := by rw [aStep]; exact length
  rw [aLength] at route bRegs
  obtain rfl := choose.toLoaded.unique route
  have codeB : ImageLoaded base b := fun j hj => by rw [bMem]; exact codeA j hj
  have lengths : ∀ p ∈ bitLength, 0 < p.2 := by
    intro p member
    exact of_decide_eq_true (List.all_eq_true.mp
      (show bitLength.all (fun p => decide (0 < p.2)) = true by decide) p member)
  obtain ⟨computed, calcRun, _, _, _, cRegs⟩ := length_fragment base bitLength 0x88 b bLive codeB bPC
    lengths (by decide) suffix_bytes.2.2.2.2.2.1
  obtain rfl := counting.toLoaded.unique calcRun
  have count : c.regs.get .rax = BitVec.ofNat 64 (padBlocks r) <<< 6 := by
    simp [cRegs, lengthRegs, bitLength, LengthOp.eval, bRegs, Regs.get_set_ne]
  have cStack : c.regs.get .rsp = s.regs.get .rsp := by
    simp [cRegs, lengthRegs, bitLength, LengthOp.eval, bRegs, aStep, Regs.get_set_ne]
  have stored : s.regs.get .rsp + (BitVec.ofNat 64 (padBlocks r) <<< 6) - 8 =
      s.regs.get .rsp + BitVec.ofNat 64 (lengthOffset r) := by
    by_cases h : r < 56 <;> simp [padBlocks, lengthOffset, h, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  refine BoundedAccesses.append (mark.bounded_single ?_) (BoundedAccesses.append
    (choose.noData_bounded ?_) (BoundedAccesses.append (counting.noData_bounded ?_) (save.bounded_single ?_)))
  · intro v h p hp
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨j,hj,rfl⟩ := hp
    refine ⟨r+j,by change j < 1 at hj; omega,?_⟩
    change s.regs.get .rsp + s.regs.get .r9 * 1#64 + 0#64 + BitVec.ofNat 64 j = _
    rw [BitVec.mul_one, BitVec.add_zero, av, BitVec.ofNat_add, BitVec.add_assoc]
  · intro i h st
    unfold chooseCode at h
    split at h <;> simp only [List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at h
    · rcases h with rfl | rfl | rfl <;> rfl
    · rcases h with rfl | rfl | rfl | rfl <;> rfl
  · intro i h st
    simp only [bitLength, lengthInstrs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  · intro v h p hp
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨j,hj,rfl⟩ := hp
    refine ⟨lengthOffset r + j,by
      have bounds := Crypto.ARM64.Imported.lengthOffset_bounds r small
      change j < 8 at hj
      omega,?_⟩
    change c.regs.get .rsp + c.regs.get .rax * 1#64 + (-8 : Val) + BitVec.ofNat 64 j = _
    rw [BitVec.mul_one, cStack, count, ← BitVec.sub_eq_add_neg, stored, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.X86_64.SHA
