import Proofs.X86_64.SHAPaddingControl

namespace Crypto.X86_64.SHA
open X86

private def testTail : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r9),3⟩
private def tailExit : Instr := ⟨.jcc .ae 14,2⟩
private def loadByte : Instr := ⟨.movx .zero .d .b .r11 (.mem {base := some .r10,index := some .rax}),5⟩
private def storeByte : Instr := ⟨.mov .b (.mem {base := some .rsp,index := some .rax,disp := 0}) (.reg .r11),4⟩
private def jumpTail : Instr := ⟨.jmp (.rel (-19)),2⟩

private def increment : Instr := ⟨.un .inc .q (.reg .rax), 3⟩

private theorem tail_bytes :
    decodeAt image 0x60 = some testTail ∧ decodeAt image 0x63 = some tailExit ∧
    decodeAt image 0x65 = some loadByte ∧ decodeAt image 0x6a = some storeByte ∧
    decodeAt image 0x6e = some increment ∧ decodeAt image 0x71 = some jumpTail := by decide +kernel

def padBase (s : Cpu) := s.regs.get .rsp
private def copyAddr (s : Cpu) := padBase s + s.regs.get .rax
private def sourceByte (s : Cpu) := s.mem.read (s.regs.get .r10+s.regs.get .rax)

private theorem cmp_tail_step (s : Cpu) (live : s.ms = none) :
    X86.step testTail s = {s with rip := s.rip+3, flags := Flags.sub .q (s.regs.get .rax) (s.regs.get .r9) s.flags} := by
  simp [testTail, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip]

def copyTestCode : List Instr := [testTail, tailExit]

private theorem copy_test (base : Val) (s : Cpu) (live : s.stopped = false)
    (pc : s.rip = base + 0x60) (loaded : ImageLoaded base s)
    (valid : canonical (base + 0x73) = true) :
    ∃ out, LoadedSteps base copyTestCode s out ∧ out.stopped = false ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧
      out.rip = if (s.regs.get .rax).toNat < (s.regs.get .r9).toNat then base + 0x65 else base + 0x73 := by
  let a := X86.step testTail s
  have one := loadedOne base s testTail 0x60 loaded live pc (by decide) (by decide) tail_bytes.1
  have aEq := cmp_tail_step s (noError s live)
  have ok : a.stopped = false := by show (X86.step testTail s).stopped = _; rw [aEq]; exact live
  have next : a.rip = base + 0x63 := by
    show (X86.step testTail s).rip = _
    simp [aEq, pc, BitVec.add_assoc]
  have imageA : ImageLoaded base a := by
    intro j hj
    show (X86.step testTail s).mem.read _ = _
    rw [aEq]
    exact loaded j hj
  have two := loadedOne base a tailExit 0x63 imageA ok next (by decide) (by decide) tail_bytes.2.1
  have good : canonical (a.rip + 2 + 14) = true := by simpa [next, BitVec.add_assoc] using valid
  refine ⟨_, one.append two, ?_⟩
  rw [show X86.step tailExit a = _ from Crypto.X86_64.branch_run a .ae 2 14 (noError a ok) good]
  by_cases h : (s.regs.get .rax).toNat < (s.regs.get .r9).toNat <;>
    simp [a, aEq, pc, Cpu.stopped, noError s live, Cc.eval, Flags.sub, Flags.subCF, Value.uval, BitVec.add_assoc, h]

private theorem trunc8 (v : Val) : Value.trunc .b v = (v.setWidth 8).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Value.trunc, BitVec.getLsbD_and, Size.mask_getLsbD, Size.bits,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, Bool.and_comm]
  rfl

private theorem load_byte_step (s : Cpu) (live : s.ms = none) :
    X86.step loadByte s = {s with regs := s.regs.set .r11 ((sourceByte s).setWidth 64), rip := s.rip+5} := by
  simp [loadByte, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Scale.toVal, Mem.readSize, Size.bytes, Mem.readN, Value.zext, Value.writeView,
    trunc8, Crypto.X86_64.trunc32, sourceByte]


private theorem store_byte_step (s : Cpu) (live : s.ms = none) :
    X86.step storeByte s = {s with mem := s.mem.write (copyAddr s) ((s.regs.get .r11).setWidth 8), rip := s.rip+4} := by
  simp [storeByte, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Scale.toVal, Mem.writeSize,
    Size.bytes, Mem.writeN, trunc8, padBase, copyAddr, BitVec.add_assoc]

private theorem jump_tail_step (s : Cpu) (live : s.ms = none) (base : Val) (pc : s.rip = base+0x71)
    (good : canonical (base+0x60) = true) : X86.step jumpTail s = {s with rip := base+0x60} := by
  change canonical (base+0x60#64) = true at good
  simp [jumpTail,X86.step,Cpu.stopped,live,Cpu.setRipChecked,pc,BitVec.add_assoc,good]



private theorem inc_step (s : Cpu) (live : s.ms = none) :
    X86.step increment s =
      {s with regs := s.regs.set .rax (s.regs.get .rax + 1), flags := Flags.inc .q (s.regs.get .rax) s.flags, rip := s.rip + 3} := by
  simp [increment, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.addResult, Value.writeView]

private def copyBodyCode := [loadByte, storeByte, increment, jumpTail]

set_option maxRecDepth 8192 in
private theorem copy_body (base : Val) (s : Cpu) (live : s.stopped = false) (pc : s.rip = base + 0x65)
    (loaded : ImageLoaded base s) (good : canonical (base + 0x60) = true)
    (sep : ∀ j, j < image.size → base + BitVec.ofNat 64 j ≠ copyAddr s) :
    ∃ out, LoadedSteps base copyBodyCode s out ∧ out.stopped = false ∧ out.rip = base + 0x60 ∧
      out.mem = s.mem.write (copyAddr s) (sourceByte s) ∧
      out.regs = (s.regs.set .r11 ((sourceByte s).setWidth 64)).set .rax (s.regs.get .rax + 1) := by
  let a := X86.step loadByte s
  have sa := load_byte_step s (noError s live)
  have r1 := loadedOne base s loadByte 0x65 loaded live pc (by decide) (by decide) tail_bytes.2.2.1
  have aok : a.stopped = false := by show (X86.step loadByte s).stopped = _; rw [sa]; exact live
  have ap : a.rip = base + 0x6a := by simp [a, sa, pc, BitVec.add_assoc]
  have am : a.mem = s.mem := by rw [show a = _ from sa]
  have ac : ImageLoaded base a := by intro j hj; rw [am]; exact loaded j hj
  have r2 := loadedOne base a storeByte 0x6a ac aok ap (by decide) (by decide) tail_bytes.2.2.2.1
  let b := X86.step storeByte a
  have sb := store_byte_step a (noError a aok)
  have bm : b.mem = s.mem.write (copyAddr s) (sourceByte s) := by
    simp [b, sb, a, sa, copyAddr, padBase, Regs.get_set_ne]
  have bok : b.stopped = false := by show (X86.step storeByte a).stopped = _; rw [sb]; exact aok
  have bp : b.rip = base + 0x6e := by simp [b, sb, ap, BitVec.add_assoc]
  have bc : ImageLoaded base b := by
    intro j hj
    rw [bm, Mem.read_write_ne _ _ _ _ (sep j hj), loaded _ hj]
  have r3 := loadedOne base b increment 0x6e bc bok bp (by decide) (by decide) tail_bytes.2.2.2.2.1
  let c := X86.step increment b
  have sc := inc_step b (noError b bok)
  have cok : c.stopped = false := by show (X86.step increment b).stopped = _; rw [sc]; exact bok
  have cp : c.rip = base + 0x71 := by simp [c, sc, bp, BitVec.add_assoc]
  have cm : c.mem = b.mem := by rw [show c = _ from sc]
  have cc : ImageLoaded base c := by intro j hj; rw [cm]; exact bc j hj
  have r4 := loadedOne base c jumpTail 0x71 cc cok cp (by decide) (by decide) tail_bytes.2.2.2.2.2
  refine ⟨_, r1.append (r2.append (r3.append r4)), ?_⟩
  rw [jump_tail_step c (noError c cok) base cp good]
  exact ⟨cok, rfl, cm.trans bm, by simp [c, sc, b, sb, a, sa, Regs.get_set_ne]⟩

structure CopyState (s out : Cpu) (n : Nat) : Prop where
  live : out.stopped = false
  regs : ∀ r, r ≠ .r11 → r ≠ .rax → out.regs.get r = s.regs.get r
  index : out.regs.get .rax = BitVec.ofNat 64 n
  frame : ∀ p, n ≤ (p-padBase s).toNat → out.mem.read p = s.mem.read p
  bytes : ∀ j, j < n → out.mem.read (padBase s+BitVec.ofNat 64 j) = s.mem.read (s.regs.get .r10+BitVec.ofNat 64 j)

attribute [local irreducible] image X86.step

def copyPrefixCode (n : Nat) : List Instr :=
  (List.replicate n (copyTestCode ++ copyBodyCode)).flatten

theorem copy_prefix (base : Val) (s : Cpu) (live : s.stopped = false) (pc : s.rip = base+0x60)
    (loaded : ImageLoaded base s) (index : s.regs.get .rax = 0)
    (sites : canonical (base+0x73) = true ∧ canonical (base+0x60) = true)
    (rem : Nat) (length : (s.regs.get .r9).toNat = rem) (small : rem < 64)
    (sep : ∀ j, j < image.size → 64 ≤ (base+BitVec.ofNat 64 j-padBase s).toNat)
    (src : ∀ j, j < rem → 64 ≤ (s.regs.get .r10+BitVec.ofNat 64 j-padBase s).toNat)
    (n : Nat) (bound : n ≤ rem) :
    ∃ out, LoadedSteps base (copyPrefixCode n) s out ∧ out.rip = base+0x60 ∧ CopyState s out n := by
  induction n with
  | zero => exact ⟨s, .nil s,pc,⟨live,fun _ _ _ => rfl,index,fun _ _ => rfl,fun _ h => by omega⟩⟩
  | succ n ih =>
    obtain ⟨mid, prefixRun, mpc, prev⟩ := ih (by omega)
    have code : ImageLoaded base mid := fun j hj => (prev.frame _ (Nat.le_trans (by omega) (sep j hj))).trans (loaded j hj)
    obtain ⟨a, test, ok, mem, regs, rip⟩ := copy_test base mid prev.live mpc code sites.1
    have taken : (mid.regs.get .rax).toNat < (mid.regs.get .r9).toNat := by
      rw [prev.index, prev.regs _ (by decide) (by decide), length, BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [if_pos taken] at rip
    have idx : a.regs.get .rax = BitVec.ofNat 64 n := (congrArg (fun r : Regs => r.get .rax) regs).trans prev.index
    have reg (r : GPR) (x : r ≠ .r11) (y : r ≠ .rax) : a.regs.get r = s.regs.get r :=
      (congrArg (fun rs : Regs => rs.get r) regs).trans (prev.regs _ x y)
    have addr : copyAddr a = padBase s+BitVec.ofNat 64 n := by rw [copyAddr,padBase,reg _ (by decide) (by decide),idx,padBase]
    have different (p : Val) (h : n < (p-padBase s).toNat) : p ≠ copyAddr a := by
      intro eq
      rw [eq,addr,Crypto.ARM64.Imported.address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
      omega
    have ac : ImageLoaded base a := by intro j hj; rw [mem]; exact code j hj
    obtain ⟨out, body, hl, hp, hm, hr⟩ := copy_body base a ok rip ac sites.2
      (fun j hj => different _ (Nat.lt_of_lt_of_le (by omega) (sep j hj)))
    have value : sourceByte a = s.mem.read (s.regs.get .r10+BitVec.ofNat 64 n) := by
      rw [sourceByte,reg _ (by decide) (by decide),idx,mem]
      exact prev.frame _ (Nat.le_trans (by omega) (src n (by omega)))
    refine ⟨out, ?_, hp, ⟨hl, ?_, ?_, ?_, ?_⟩⟩
    · simpa [copyPrefixCode, List.replicate_succ', List.flatten_append, List.append_assoc] using
        prefixRun.append (test.append body)
    · intro r x y
      simpa [hr, Regs.get_set_ne _ _ _ _ (Ne.symm x), Regs.get_set_ne _ _ _ _ (Ne.symm y)] using reg r x y
    · simp [hr,idx,BitVec.ofNat_add]
    · intro p h
      rw [hm,Mem.read_write_ne _ _ _ _ (different p (by omega)),mem,prev.frame _ (by omega)]
    · intro j hj
      by_cases eq : j = n
      · subst j; rw [hm,← addr,Mem.read_write_same,value]
      · have ne : padBase s+BitVec.ofNat 64 j ≠ copyAddr a := by
          intro e
          rw [addr] at e
          have h := congrArg (fun v => (v-padBase s).toNat) e
          simp only [Crypto.ARM64.Imported.address_delta,BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : j < 2^64),Nat.mod_eq_of_lt (by omega : n < 2^64)] at h
          exact eq h
        rw [hm,Mem.read_write_ne _ _ _ _ ne,mem,prev.bytes j (by omega)]

theorem tail_copy_loaded (base : Val) (s : Cpu) (live : s.stopped = false) (pc : s.rip = base+0x60)
    (loaded : ImageLoaded base s) (index : s.regs.get .rax = 0)
    (sites : canonical (base+0x73) = true ∧ canonical (base+0x60) = true)
    (rem : Nat) (length : (s.regs.get .r9).toNat = rem) (small : rem < 64)
    (sep : ∀ j, j < image.size → 64 ≤ (base+BitVec.ofNat 64 j-padBase s).toNat)
    (src : ∀ j, j < rem → 64 ≤ (s.regs.get .r10+BitVec.ofNat 64 j-padBase s).toNat) :
    ∃ out, LoadedSteps base (copyPrefixCode rem ++ copyTestCode) s out ∧ out.rip = base+0x73 ∧ CopyState s out rem := by
  obtain ⟨mid, run, mpc, copy⟩ := copy_prefix base s live pc loaded index sites rem length small sep src rem (by omega)
  obtain ⟨out, test, ok, mem, regs, rip⟩ := copy_test base mid copy.live mpc
    (fun j hj => (copy.frame _ (Nat.le_trans (by omega) (sep j hj))).trans (loaded j hj)) sites.1
  have stop : ¬ (mid.regs.get .rax).toNat < (mid.regs.get .r9).toNat := by
    rw [copy.index,copy.regs _ (by decide) (by decide),length,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨out, run.append test, by simpa only [if_neg stop] using rip,
    ⟨ok,fun r x y => (congrArg (fun v : Regs => v.get r) regs).trans (copy.regs r x y),
      (congrArg (fun v : Regs => v.get .rax) regs).trans copy.index,
      fun p h => (congrArg (fun m : Mem => m.read p) mem).trans (copy.frame p h),
      fun j h => (congrArg (fun m : Mem => m.read _) mem).trans (copy.bytes j h)⟩⟩

theorem copy_test_no_data (i : Instr) (member : i ∈ copyTestCode) (s : Cpu) :
    accessTrace i s = some [] := by
  simp only [copyTestCode, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> rfl

private theorem copy_body_footprint {base s out events}
    (run : ObservedSteps base copyBodyCode s out events) :
    BoundedAccesses (Span (s.regs.get .r10 + s.regs.get .rax) 1)
      (Span (s.regs.get .rsp + s.regs.get .rax) 1) events := by
  change ObservedSteps base ([loadByte] ++ [storeByte] ++ [increment] ++ [jumpTail]) s out events at run
  simp only [List.append_assoc] at run
  obtain ⟨a,sa,more,rfl,step1,more1⟩ := run.splitAt
  obtain ⟨b,sb,more,rfl,step2,more2⟩ := more1.splitAt
  obtain ⟨c,sc,sd,rfl,step3,step4⟩ := more2.splitAt
  have regs : a.regs.get .rsp = s.regs.get .rsp ∧ a.regs.get .rax = s.regs.get .rax := by
    cases step1 with
    | step f t _ terminal =>
      cases terminal
      obtain ⟨live,ran⟩ := ObservedSteps.exec_of_loaded f t
      rw [← ran, load_byte_step _ (noError _ live)]
      exact ⟨Regs.get_set_ne _ _ _ _ (by decide : GPR.r11 ≠ .rsp),
        Regs.get_set_ne _ _ _ _ (by decide : GPR.r11 ≠ .rax)⟩
  refine BoundedAccesses.append (step1.bounded_single ?_) ?_
  · intro v h p hp
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨j,hj,rfl⟩ := hp
    refine ⟨j,hj,?_⟩
    change s.regs.get .r10 + s.regs.get .rax * 1#64 + 0#64 + BitVec.ofNat 64 j = _
    rw [BitVec.mul_one, BitVec.add_zero]
  refine BoundedAccesses.append (step2.bounded_single ?_)
    (BoundedAccesses.append (step3.bounded_single (by intro v h; cases h))
      (step4.bounded_single (by intro v h; cases h)))
  intro v h p hp
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨j,hj,rfl⟩ := hp
  refine ⟨j,hj,?_⟩
  change a.regs.get .rsp + a.regs.get .rax * 1#64 + 0#64 + BitVec.ofNat 64 j = _
  rw [BitVec.mul_one, BitVec.add_zero, regs.1, regs.2]

theorem copy_prefix_footprint {base s out events n}
    (run : ObservedSteps base (copyPrefixCode n) s out events)
    (live : s.stopped = false) (pc : s.rip = base+0x60)
    (loaded : ImageLoaded base s) (index : s.regs.get .rax = 0)
    (sites : canonical (base+0x73) = true ∧ canonical (base+0x60) = true)
    (rem : Nat) (length : (s.regs.get .r9).toNat = rem) (small : rem < 64)
    (sep : ∀ j, j < image.size → 64 ≤ (base+BitVec.ofNat 64 j-padBase s).toNat)
    (src : ∀ j, j < rem → 64 ≤ (s.regs.get .r10+BitVec.ofNat 64 j-padBase s).toNat)
    (bound : n ≤ rem) :
    BoundedAccesses (Span (s.regs.get .r10) n) (Span (s.regs.get .rsp) n) events := by
  induction n generalizing out events with
  | zero =>
    cases run
    intro e h
    cases h
  | succ n ih =>
    have tape : copyPrefixCode (n+1) = copyPrefixCode n ++ copyTestCode ++ copyBodyCode := by
      unfold copyPrefixCode
      rw [List.replicate_succ', List.flatten_append]
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    rw [tape, List.append_assoc] at run
    obtain ⟨mid,left,more,rfl,front,rest⟩ := run.splitAt
    obtain ⟨gate,center,right,rfl,test,body⟩ := rest.splitAt
    obtain ⟨computed, steps, midPC, state⟩ :=
      copy_prefix base s live pc loaded index sites rem length small sep src n (by omega)
    obtain rfl := front.toLoaded.unique steps
    have midLoaded : ImageLoaded base mid := fun j hj =>
      (state.frame _ (Nat.le_trans (by omega : n ≤ 64) (sep j hj))).trans (loaded j hj)
    obtain ⟨tested, testedSteps, _, _, gateRegs,_⟩ := copy_test base mid state.live midPC midLoaded sites.1
    obtain rfl := test.toLoaded.unique testedSteps
    have source : gate.regs.get .r10 = s.regs.get .r10 :=
      (congrArg (fun r : Regs => r.get .r10) gateRegs).trans (state.regs .r10 (by decide) (by decide))
    have stack : gate.regs.get .rsp = s.regs.get .rsp :=
      (congrArg (fun r : Regs => r.get .rsp) gateRegs).trans (state.regs .rsp (by decide) (by decide))
    have offset : gate.regs.get .rax = BitVec.ofNat 64 n :=
      (congrArg (fun r : Regs => r.get .rax) gateRegs).trans state.index
    have earlier := ih front (by omega : n ≤ rem)
    refine BoundedAccesses.append (earlier.weaken ?_ ?_) (BoundedAccesses.append
      (test.noData_bounded copy_test_no_data) ((copy_body_footprint body).weaken ?_ ?_))
    · intro p dp
      obtain ⟨j,jh,jp⟩ := dp
      exact ⟨j,by omega,jp⟩
    · intro p dp
      obtain ⟨j,jh,jp⟩ := dp
      exact ⟨j,by omega,jp⟩
    · intro p dp
      obtain ⟨j,jh,jp⟩ := dp
      obtain rfl : j = 0 := by omega
      refine ⟨n,by omega,?_⟩
      simpa only [source,offset,BitVec.add_zero] using jp
    · intro p dp
      obtain ⟨j,jh,jp⟩ := dp
      obtain rfl : j = 0 := by omega
      refine ⟨n,by omega,?_⟩
      simpa only [stack,offset,BitVec.add_zero] using jp


theorem copy_test_trace_eq {base s t out other x y}
    (l : ObservedSteps base copyTestCode s out x) (r : ObservedSteps base copyTestCode t other y)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (endPC : out.rip = other.rip) (endSP : out.regs.get .rsp = other.regs.get .rsp) : x = y := by
  change ObservedSteps base ([testTail] ++ [tailExit]) s out x at l
  change ObservedSteps base ([testTail] ++ [tailExit]) t other y at r
  obtain ⟨a,lx,ly,rfl,la,lb⟩ := l.splitAt
  obtain ⟨b,rx,ry,rfl,ra,rb⟩ := r.splitAt
  obtain ⟨live,step⟩ := la.single_step
  obtain ⟨live',step'⟩ := ra.single_step
  rw [cmp_tail_step _ (noError _ live)] at step
  rw [cmp_tail_step _ (noError _ live')] at step'
  have nextPC : a.rip = b.rip := by rw [← step,← step']; change s.rip + (3 : Val) = t.rip + 3; rw [pc]
  have nextSP : a.regs.get .rsp = b.regs.get .rsp := by rw [← step,← step']; exact sp
  rw [la.single_trace_eq ra pc sp nextPC nextSP rfl, lb.single_trace_eq rb nextPC nextSP endPC endSP rfl]

private theorem copy_body_trace_eq {base s t out other x y}
    (l : ObservedSteps base copyBodyCode s out x) (r : ObservedSteps base copyBodyCode t other y)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (src : s.regs.get .r10 = t.regs.get .r10) (idx : s.regs.get .rax = t.regs.get .rax)
    (endPC : out.rip = other.rip) (endSP : out.regs.get .rsp = other.regs.get .rsp) : x = y := by
  change ObservedSteps base ([loadByte] ++ [storeByte] ++ [increment] ++ [jumpTail]) s out x at l
  change ObservedSteps base ([loadByte] ++ [storeByte] ++ [increment] ++ [jumpTail]) t other y at r
  simp only [List.append_assoc] at l r
  obtain ⟨a,lx,more,rfl,la,lrest⟩ := l.splitAt
  obtain ⟨b,ly,more,rfl,lb,lrest⟩ := lrest.splitAt
  obtain ⟨c,lz,lu,rfl,lc,ld⟩ := lrest.splitAt
  obtain ⟨e,rx,more,rfl,ra,rrest⟩ := r.splitAt
  obtain ⟨f,ry,more,rfl,rb,rrest⟩ := rrest.splitAt
  obtain ⟨g,rz,ru,rfl,rc,rd⟩ := rrest.splitAt
  have loadInfo {s out events} (run : ObservedSteps base [loadByte] s out events) :
      out.rip = s.rip + 5 ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rax = s.regs.get .rax := by
    obtain ⟨live,ran⟩ := run.single_step
    rw [← ran,load_byte_step _ (noError _ live)]
    simp [Regs.get_set_ne]
  have storeInfo {s out events} (run : ObservedSteps base [storeByte] s out events) :
      out.rip = s.rip + 4 ∧ out.regs.get .rsp = s.regs.get .rsp := by
    obtain ⟨live,ran⟩ := run.single_step
    rw [← ran,store_byte_step _ (noError _ live)]
    exact ⟨rfl,rfl⟩
  have incInfo {s out events} (run : ObservedSteps base [increment] s out events) :
      out.rip = s.rip + 3 ∧ out.regs.get .rsp = s.regs.get .rsp := by
    obtain ⟨live,ran⟩ := run.single_step
    rw [← ran,inc_step _ (noError _ live)]
    simp [Regs.get_set_ne]
  have aPC : a.rip = e.rip := by rw [(loadInfo la).1,(loadInfo ra).1,pc]
  have aSP : a.regs.get .rsp = e.regs.get .rsp := by rw [(loadInfo la).2.1,(loadInfo ra).2.1,sp]
  have aIdx : a.regs.get .rax = e.regs.get .rax := by rw [(loadInfo la).2.2,(loadInfo ra).2.2,idx]
  have bPC : b.rip = f.rip := by rw [(storeInfo lb).1,(storeInfo rb).1,aPC]
  have bSP : b.regs.get .rsp = f.regs.get .rsp := by rw [(storeInfo lb).2,(storeInfo rb).2,aSP]
  have cPC : c.rip = g.rip := by rw [(incInfo lc).1,(incInfo rc).1,bPC]
  have cSP : c.regs.get .rsp = g.regs.get .rsp := by rw [(incInfo lc).2,(incInfo rc).2,bSP]
  have loadData : accessTrace loadByte s = accessTrace loadByte t := by
    change some [(⟨false,s.regs.get .r10 + s.regs.get .rax * 1#64 + 0#64,1⟩ : Crypto.ARM64.Imported.DataAccess)] =
      some [(⟨false,t.regs.get .r10 + t.regs.get .rax * 1#64 + 0#64,1⟩ : Crypto.ARM64.Imported.DataAccess)]
    rw [src,idx]
  have storeData : accessTrace storeByte a = accessTrace storeByte e := by
    change some [(⟨true,a.regs.get .rsp + a.regs.get .rax * 1#64 + 0#64,1⟩ : Crypto.ARM64.Imported.DataAccess)] =
      some [(⟨true,e.regs.get .rsp + e.regs.get .rax * 1#64 + 0#64,1⟩ : Crypto.ARM64.Imported.DataAccess)]
    rw [aSP,aIdx]
  rw [la.single_trace_eq ra pc sp aPC aSP loadData, lb.single_trace_eq rb aPC aSP bPC bSP storeData,
    lc.single_trace_eq rc bPC bSP cPC cSP rfl, ld.single_trace_eq rd cPC cSP endPC endSP rfl]


structure TailEntry (base : Val) (s : Cpu) (rem : Nat) : Prop where
  live : s.stopped = false
  pc : s.rip = base + 0x60
  loaded : ImageLoaded base s
  index : s.regs.get .rax = 0
  length : (s.regs.get .r9).toNat = rem
  sep : ∀ j, j < image.size → 64 ≤ (base+BitVec.ofNat 64 j-padBase s).toNat
  src : ∀ j, j < rem → 64 ≤ (s.regs.get .r10+BitVec.ofNat 64 j-padBase s).toNat

private theorem tail_iteration {base s mid gate out rem n x y z}
    (entry : TailEntry base s rem)
    (sites : canonical (base+0x73) = true ∧ canonical (base+0x60) = true)
    (small : rem < 64) (bound : n < rem)
    (front : ObservedSteps base (copyPrefixCode n) s mid x)
    (test : ObservedSteps base copyTestCode mid gate y)
    (body : ObservedSteps base copyBodyCode gate out z) :
    mid.rip = base + 0x60 ∧ gate.rip = base + 0x65 ∧ out.rip = base + 0x60 ∧
    mid.regs.get .rsp = s.regs.get .rsp ∧ gate.regs.get .rsp = s.regs.get .rsp ∧
    out.regs.get .rsp = s.regs.get .rsp ∧ gate.regs.get .r10 = s.regs.get .r10 ∧
    gate.regs.get .rax = BitVec.ofNat 64 n := by
  obtain ⟨computed, steps, midPC, state⟩ :=
    copy_prefix base s entry.live entry.pc entry.loaded entry.index sites rem entry.length small
      entry.sep entry.src n (by omega)
  obtain rfl := front.toLoaded.unique steps
  have midLoaded : ImageLoaded base mid := fun j hj =>
    (state.frame _ (Nat.le_trans (by omega : n ≤ 64) (entry.sep j hj))).trans (entry.loaded j hj)
  obtain ⟨tested,testedSteps,gateLive,gateMem,gateRegs,gatePC⟩ :=
    copy_test base mid state.live midPC midLoaded sites.1
  obtain rfl := test.toLoaded.unique testedSteps
  have midSP := state.regs .rsp (by decide) (by decide)
  have stack := (congrArg (fun r : Regs => r.get .rsp) gateRegs).trans midSP
  have source := (congrArg (fun r : Regs => r.get .r10) gateRegs).trans (state.regs .r10 (by decide) (by decide))
  have offset := (congrArg (fun r : Regs => r.get .rax) gateRegs).trans state.index
  have actualPC : gate.rip = base + 0x65 := by
    rw [gatePC,state.index,state.regs .r9 (by decide) (by decide),entry.length,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega),if_pos bound]
  have gateLoaded : ImageLoaded base gate := fun j hj => by rw [gateMem]; exact midLoaded j hj
  have distinct : ∀ j, j < image.size → base + BitVec.ofNat 64 j ≠ copyAddr gate := by
    intro j hj equality
    have away := entry.sep j hj
    rw [equality] at away
    change 64 ≤ (gate.regs.get .rsp + gate.regs.get .rax - s.regs.get .rsp).toNat at away
    rw [stack,offset,BitVec.add_comm (s.regs.get .rsp),BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega)] at away
    omega
  obtain ⟨copied,copiedSteps,_,outPC,_,outRegs⟩ :=
    copy_body base gate gateLive actualPC gateLoaded sites.2 distinct
  obtain rfl := body.toLoaded.unique copiedSteps
  refine ⟨midPC,actualPC,outPC,midSP,stack,?_,source,offset⟩
  rw [outRegs,Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.r11 ≠ .rsp),stack]

theorem copy_prefix_trace_eq {base s t out other rem n x y}
    (l : ObservedSteps base (copyPrefixCode n) s out x)
    (r : ObservedSteps base (copyPrefixCode n) t other y)
    (lEntry : TailEntry base s rem) (rEntry : TailEntry base t rem)
    (sites : canonical (base+0x73) = true ∧ canonical (base+0x60) = true)
    (small : rem < 64) (bound : n ≤ rem)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (src : s.regs.get .r10 = t.regs.get .r10) :
    x = y := by
  induction n generalizing out other x y with
  | zero =>
    cases l
    cases r
    rfl
  | succ n ih =>
    have tape : copyPrefixCode (n+1) = copyPrefixCode n ++ copyTestCode ++ copyBodyCode := by
      unfold copyPrefixCode
      rw [List.replicate_succ',List.flatten_append]
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
    rw [tape,List.append_assoc] at l r
    obtain ⟨a,lx,more,rfl,la,lrest⟩ := l.splitAt
    obtain ⟨b,ly,lz,rfl,lb,lc⟩ := lrest.splitAt
    obtain ⟨c,rx,more,rfl,ra,rrest⟩ := r.splitAt
    obtain ⟨d,ry,rz,rfl,rb,rc⟩ := rrest.splitAt
    obtain ⟨laPC,lbPC,lcPC,laSP,lbSP,lcSP,lbSrc,lbIdx⟩ :=
      tail_iteration lEntry sites small (by omega) la lb lc
    obtain ⟨raPC,rbPC,rcPC,raSP,rbSP,rcSP,rbSrc,rbIdx⟩ :=
      tail_iteration rEntry sites small (by omega) ra rb rc
    rw [ih la ra (by omega),copy_test_trace_eq lb rb (laPC.trans raPC.symm)
      (by rw [laSP,raSP,sp]) (lbPC.trans rbPC.symm) (by rw [lbSP,rbSP,sp]),
      copy_body_trace_eq lc rc (lbPC.trans rbPC.symm) (by rw [lbSP,rbSP,sp])
        (by rw [lbSrc,rbSrc,src]) (lbIdx.trans rbIdx.symm) (lcPC.trans rcPC.symm) (by rw [lcSP,rcSP,sp])]

end Crypto.X86_64.SHA
