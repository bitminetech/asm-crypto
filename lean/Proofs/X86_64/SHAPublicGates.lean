import Proofs.X86_64.SHALoopFootprint

namespace Crypto.X86_64.SHA

open X86 EthLib.Cryptography.Hash.Sha256

theorem register_test_trace_eq {base r len disp s t out other left right}
    (l : ObservedSteps base (registerTest r len disp) s out left)
    (q : ObservedSteps base (registerTest r len disp) t other right)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (endPC : out.rip = other.rip) (endSP : out.regs.get .rsp = other.regs.get .rsp) :
    left = right := by
  change ObservedSteps base [⟨.bin .test .q (.reg r) (.reg r), 3⟩, ⟨.jcc .e disp, len⟩] s out left at l
  change ObservedSteps base [⟨.bin .test .q (.reg r) (.reg r), 3⟩, ⟨.jcc .e disp, len⟩] t other right at q
  cases l with
  | @step i code s mid out a xs sf st sa more =>
    cases q with
    | @step _ _ t next _ b ys tf tt ta more' =>
      obtain ⟨sLive,sStep⟩ := ObservedSteps.exec_of_loaded sf st
      obtain ⟨tLive,tStep⟩ := ObservedSteps.exec_of_loaded tf tt
      have info (v : Cpu) (live : v.stopped = false) :
          let u := X86.step ⟨.bin .test .q (.reg r) (.reg r), 3⟩ v
          u.rip = v.rip+3 ∧ u.regs = v.regs := by
        simp [X86.step, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
          Cpu.setFlags, Cpu.setRip, Cpu.undefBit]
      have sInfo : mid.rip = s.rip+3 ∧ mid.regs = s.regs := sStep ▸ info s sLive
      have tInfo : next.rip = t.rip+3 ∧ next.regs = t.regs := tStep ▸ info t tLive
      have nextPC : mid.rip = next.rip := by rw [sInfo.1,tInfo.1,pc]
      have nextSP : mid.regs.get .rsp = next.regs.get .rsp := by rw [sInfo.2,tInfo.2,sp]
      have data : a = b := Option.some.inj (sa.symm.trans (show some ([] : List _) = some b from ta))
      refine congrArg₂ List.cons (Event.eq_of_public pc nextPC sp nextSP data) ?_
      cases more with
      | @step _ _ _ mid' _ a' _ _ _ sa' tail =>
        cases more' with
        | @step _ _ _ next' _ b' _ _ _ ta' tail' =>
          cases tail
          cases tail'
          have data : a' = b' := Option.some.inj (sa'.symm.trans (show some ([] : List _) = some b' from ta'))
          exact congrArg (fun e => [e]) (Event.eq_of_public nextPC endPC nextSP endSP data)

theorem advance_loop_trace_eq {base s t out other left right}
    (l : ObservedSteps base advanceLoop s out left)
    (r : ObservedSteps base advanceLoop t other right)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (endPC : out.rip = other.rip) (endSP : out.regs.get .rsp = other.regs.get .rsp) :
    left = right := by
  let a : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 64),4⟩
  let b : Instr := ⟨.un .dec .q (.reg .r8),3⟩
  let c : Instr := ⟨.jmp (.rel (-0x2ab)),5⟩
  change ObservedSteps base ([a] ++ [b] ++ [c]) s out left at l
  change ObservedSteps base ([a] ++ [b] ++ [c]) t other right at r
  simp only [List.append_assoc] at l r
  obtain ⟨s1,l1,more,rfl,ls1,lrest⟩ := l.splitAt
  obtain ⟨s2,l2,l3,rfl,ls2,ls3⟩ := lrest.splitAt
  obtain ⟨t1,r1,more,rfl,rs1,rrest⟩ := r.splitAt
  obtain ⟨t2,r2,r3,rfl,rs2,rs3⟩ := rrest.splitAt
  have single {i : Instr} {a b c d : Cpu} {x y}
      (l : ObservedSteps base [i] a b x) (r : ObservedSteps base [i] c d y)
      (pc : a.rip = c.rip) (sp : a.regs.get .rsp = c.regs.get .rsp)
      (npc : b.rip = d.rip) (nsp : b.regs.get .rsp = d.regs.get .rsp)
      (noData : ∀ state, accessTrace i state = some []) : x = y := by
    cases l with
    | step f t access tail =>
      cases r with
      | step f' t' access' tail' =>
        cases tail
        cases tail'
        have same := Option.some.inj (access.symm.trans ((noData a).trans ((noData c).symm.trans access')))
        exact congrArg (fun e => [e]) (Event.eq_of_public pc npc sp nsp same)
  have addInfo {v u : Cpu} {e} (run : ObservedSteps base [a] v u e) :
      u.rip = v.rip+4 ∧ u.regs.get .rsp = v.regs.get .rsp := by
    cases run with
    | step f t _ tail =>
      cases tail
      obtain ⟨live,ran⟩ := ObservedSteps.exec_of_loaded f t
      rw [← ran]
      simp [a, X86.step, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
        Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Regs.get_set_ne]
  have decInfo {v u : Cpu} {e} (run : ObservedSteps base [b] v u e) :
      u.rip = v.rip+3 ∧ u.regs.get .rsp = v.regs.get .rsp := by
    cases run with
    | step f t _ tail =>
      cases tail
      obtain ⟨live,ran⟩ := ObservedSteps.exec_of_loaded f t
      rw [← ran]
      simp [b, X86.step, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg,
        Cpu.setFlags, Cpu.setRip, Value.writeView, Regs.get_set_ne]
  have pc1 : s1.rip = t1.rip := by rw [(addInfo ls1).1,(addInfo rs1).1,pc]
  have sp1 : s1.regs.get .rsp = t1.regs.get .rsp := by rw [(addInfo ls1).2,(addInfo rs1).2,sp]
  have pc2 : s2.rip = t2.rip := by rw [(decInfo ls2).1,(decInfo rs2).1,pc1]
  have sp2 : s2.regs.get .rsp = t2.regs.get .rsp := by rw [(decInfo ls2).2,(decInfo rs2).2,sp1]
  rw [single ls1 rs1 pc sp pc1 sp1 (fun _ => rfl),
    single ls2 rs2 pc1 sp1 pc2 sp2 (fun _ => rfl),
    single ls3 rs3 pc2 sp2 endPC endSP (fun _ => rfl)]

structure LoopEntry (base : Val) (s : Cpu) (n : Nat) : Prop where
  loaded : ImageLoaded base s
  live : s.stopped = false
  pc : s.rip = base + 0xd1
  count : s.regs.get .r8 = BitVec.ofNat 64 n
  aligned : (s.regs.get .rax).toNat % 16 = 0

private structure PublicLoopStep (base : Val) (s test next : Cpu) (n : Nat) : Prop where
  testRegs : test.regs = s.regs
  testPC : test.rip = base + 0xda
  nextEntry : LoopEntry base next n
  block : next.regs.get .rdx = s.regs.get .rdx + 64
  sp : next.regs.get .rsp = s.regs.get .rsp
  keys : next.regs.get .rax = s.regs.get .rax

private theorem loop_step {base s test comp next n x y z}
    (entry : LoopEntry base s (n+1)) (bound : n+1 < 2^64)
    (exit : canonical (base + 0x37c) = true) (back : canonical (base + 0xd1) = true)
    (top : ObservedSteps base blockTest s test x) (compress : ObservedSteps base compressionInstructions test comp y)
    (advance : ObservedSteps base advanceLoop comp next z) :
    PublicLoopStep base s test next n := by
  obtain ⟨testActual,testSteps,testLive,testMem,testRegs,_,testPC⟩ :=
    blocks_test base s entry.loaded entry.live entry.pc exit
  obtain rfl := top.toLoaded.unique testSteps
  have actualPC : test.rip = base + 0xda := by
    rw [testPC,if_neg]
    rw [entry.count]
    intro h
    have zero := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at zero
    change n+1 = 0 at zero
    omega
  have testAligned : (test.regs.get .rax).toNat % 16 = 0 := by rw [testRegs]; exact entry.aligned
  obtain ⟨compLive,compRegs,compMem,compPC⟩ := compress.compressionState block_op_allowed testAligned testLive
  have compRip : comp.rip = base + 0x370 := by
    rw [compPC,actualPC]
    change base + BitVec.ofNat 64 0xda + BitVec.ofNat 64 (compressionInstructions.map Instr.len).sum = _
    rw [BitVec.add_assoc,← BitVec.ofNat_add,compression_decodes.2.2]
    rfl
  have compLoaded : ImageLoaded base comp := fun j hj => by rw [compMem,testMem]; exact entry.loaded j hj
  obtain ⟨nextActual,nextSteps,nextLive,nextMem,nextRegs,_,nextPC⟩ :=
    advance_loop base comp compLoaded compLive compRip back
  obtain rfl := advance.toLoaded.unique nextSteps
  have keep (r : GPR) (noD : r ≠ .rdx) (no8 : r ≠ .r8) :
      next.regs.get r = s.regs.get r := by
    rw [nextRegs, Regs.get_set_ne _ _ _ _ no8.symm, Regs.get_set_ne _ _ _ _ noD.symm,compRegs,testRegs]
  have nextCount : next.regs.get .r8 = BitVec.ofNat 64 n := by
    rw [nextRegs, Regs.get_set_same,compRegs,testRegs,entry.count,BitVec.ofNat_add]
    change BitVec.ofNat 64 n + 1#64 - 1#64 = _
    rw [BitVec.add_sub_cancel]
  refine ⟨testRegs,actualPC,⟨fun j hj => by rw [nextMem]; exact compLoaded j hj,
    nextLive,nextPC,nextCount,?_⟩,?_,keep _ (by decide) (by decide),keep _ (by decide) (by decide)⟩
  · rw [keep _ (by decide) (by decide)]
    exact entry.aligned
  · rw [nextRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ .rdx), Regs.get_set_same,compRegs,testRegs]

theorem block_loop_trace_eq {base s t out other x y n}
    (l : ObservedSteps base (blockLoopCode n) s out x)
    (r : ObservedSteps base (blockLoopCode n) t other y)
    (lEntry : LoopEntry base s n) (rEntry : LoopEntry base t n) (bound : n < 2^64)
    (exit : canonical (base + 0x37c) = true) (back : canonical (base + 0xd1) = true)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (block : s.regs.get .rdx = t.regs.get .rdx) (keys : s.regs.get .rax = t.regs.get .rax) :
    x = y := by
  induction n generalizing s t x y with
  | zero =>
    obtain ⟨one,oneRun,_,_,oneRegs,_,onePC⟩ := blocks_test base s lEntry.loaded lEntry.live lEntry.pc exit
    obtain ⟨two,twoRun,_,_,twoRegs,_,twoPC⟩ := blocks_test base t rEntry.loaded rEntry.live rEntry.pc exit
    obtain rfl := l.toLoaded.unique oneRun
    obtain rfl := r.toLoaded.unique twoRun
    exact register_test_trace_eq (r := .r8) (len := 6) (disp := 0x2a2) l r
      (lEntry.pc.trans rEntry.pc.symm) sp
      (by rw [onePC,twoPC,lEntry.count,rEntry.count]) (by rw [oneRegs,twoRegs,sp])
  | succ n ih =>
    simp only [blockLoopCode,List.append_assoc] at l r
    obtain ⟨la,lx,more,rfl,topL,restL⟩ := l.splitAt
    obtain ⟨lb,ly,more,rfl,compL,restL⟩ := restL.splitAt
    obtain ⟨lc,lz,lw,rfl,advL,tailL⟩ := restL.splitAt
    obtain ⟨ra,rx,more,rfl,topR,restR⟩ := r.splitAt
    obtain ⟨rb,ry,more,rfl,compR,restR⟩ := restR.splitAt
    obtain ⟨rc,rz,rw_,rfl,advR,tailR⟩ := restR.splitAt
    have left := loop_step lEntry bound exit back topL compL advL
    have right := loop_step rEntry bound exit back topR compR advR
    have testSP : la.regs.get .rsp = ra.regs.get .rsp := by rw [left.testRegs,right.testRegs,sp]
    have testPC := left.testPC.trans right.testPC.symm
    have testEq := register_test_trace_eq (r := .r8) (len := 6) (disp := 0x2a2) topL topR
      (lEntry.pc.trans rEntry.pc.symm) sp testPC testSP
    have compAlignL : (la.regs.get .rax).toNat % 16 = 0 := by rw [left.testRegs]; exact lEntry.aligned
    have compAlignR : (ra.regs.get .rax).toNat % 16 = 0 := by rw [right.testRegs]; exact rEntry.aligned
    have compEq := compression_argument_trace_equal compL compR compAlignL testPC testSP
      (by rw [left.testRegs,right.testRegs,block]) (by rw [left.testRegs,right.testRegs,keys])
    have topLive (v w : Cpu) {e : List Event} (h : ObservedSteps base compressionInstructions v w e) :
        v.stopped = false := by
      have tape : compressionInstructions = (compressionInstructions.head (by decide +kernel)) :: compressionInstructions.tail := by
        decide +kernel
      rw [tape] at h
      cases h with
      | step f t _ _ => exact (ObservedSteps.exec_of_loaded f t).1
    obtain ⟨_,leftRegs,_,leftPC⟩ := compL.compressionState block_op_allowed compAlignL (topLive _ _ compL)
    obtain ⟨_,rightRegs,_,rightPC⟩ := compR.compressionState block_op_allowed compAlignR (topLive _ _ compR)
    have nextSP : lc.regs.get .rsp = rc.regs.get .rsp := by rw [left.sp,right.sp,sp]
    have advEq := advance_loop_trace_eq advL advR (by rw [leftPC,rightPC,testPC])
      (by rw [leftRegs,rightRegs,testSP]) (left.nextEntry.pc.trans right.nextEntry.pc.symm) nextSP
    have tailEq := ih tailL tailR left.nextEntry right.nextEntry (by omega) nextSP
      (by rw [left.block,right.block,block]) (by rw [left.keys,right.keys,keys])
    rw [testEq,compEq,advEq,tailEq]


structure PreparedEntry (base : Val) (s : Cpu) (dataBlocks padBlocks : Nat) where
  initial : Spec.State
  loaded : ImageLoaded base s
  running : s.stopped = false
  rip : s.rip = base + 0xd1
  count : s.regs.get .r8 = BitVec.ofNat 64 dataBlocks
  phase : s.regs.get .r11 = BitVec.ofNat 64 padBlocks
  pool : s.regs.get .rax = base + BitVec.ofNat 64 (constantsOffset + 128)
  mask : s.getXmm .x8 = shuffleMask
  first : s.getXmm .x1 = abef initial
  second : s.getXmm .x2 = cdgh initial

private theorem prepared_public {base s dataOut padTest padStart padOut out dataBlocks padBlocks x y z u v}
    (data : ObservedSteps base (blockLoopCode dataBlocks) s dataOut x)
    (test : ObservedSteps base paddingTest dataOut padTest y)
    (switch : ObservedSteps base paddingSwitch padTest padStart z)
    (padded : ObservedSteps base (blockLoopCode padBlocks) padStart padOut u)
    (exit : ObservedSteps base paddingTest padOut out v)
    (initial : Spec.State)
    (dataBound : dataBlocks < 2^64) (padBound : padBlocks < 2^64) (nonempty : 0 < padBlocks)
    (loaded : ImageLoaded base s) (running : s.stopped = false) (rip : s.rip = base + 0xd1)
    (branchExit : canonical (base + 0x37c) = true) (branchLoop : canonical (base + 0xd1) = true)
    (branchDigest : canonical (base + 0x38f) = true) (aligned : base.toNat % 16 = 0)
    (count : s.regs.get .r8 = BitVec.ofNat 64 dataBlocks)
    (phase : s.regs.get .r11 = BitVec.ofNat 64 padBlocks)
    (pool : s.regs.get .rax = base + BitVec.ofNat 64 (constantsOffset + 128))
    (mask : s.getXmm .x8 = shuffleMask)
    (first : s.getXmm .x1 = abef initial) (second : s.getXmm .x2 = cdgh initial) :
    LoopEntry base s dataBlocks ∧ LoopEntry base padStart padBlocks ∧
    dataOut.rip = base + 0x37c ∧ padTest.rip = base + 0x381 ∧
    padOut.rip = base + 0x37c ∧ out.rip = base + 0x38f ∧
    dataOut.regs.get .rsp = s.regs.get .rsp ∧ padTest.regs.get .rsp = s.regs.get .rsp ∧
    padStart.regs.get .rsp = s.regs.get .rsp ∧ padOut.regs.get .rsp = s.regs.get .rsp ∧
    out.regs.get .rsp = s.regs.get .rsp ∧
    padStart.regs.get .rdx = s.regs.get .rsp ∧ padStart.regs.get .rax = s.regs.get .rax := by
  obtain ⟨dataActual,dataResult⟩ :=
    block_loop base s dataBlocks initial dataBound loaded running rip branchExit branchLoop aligned count pool mask first second
  obtain rfl := data.toLoaded.unique dataResult.steps
  have dataLoaded : ImageLoaded base dataOut := fun j hj => by rw [dataResult.mem]; exact loaded j hj
  obtain ⟨testActual,testSteps,testLive,testMem,testRegs,testXmm,testPC⟩ :=
    padding_test base dataOut dataLoaded dataResult.live dataResult.rip branchDigest
  obtain rfl := test.toLoaded.unique testSteps
  have nonzero : dataOut.regs.get .r11 ≠ 0 := by
    rw [dataResult.preserved .r11 (by decide) (by decide), phase]
    intro h
    have zero := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt padBound] at zero
    change padBlocks = 0 at zero
    omega
  have testRip : padTest.rip = base + 0x381 := by rw [testPC, if_neg nonzero]
  have testLoaded : ImageLoaded base padTest := fun j hj => by rw [testMem]; exact dataLoaded j hj
  obtain ⟨switchActual,switchSteps,switchLive,switchMem,switchRegs,switchXmm,switchPC⟩ :=
    padding_switch base padTest testLoaded testLive testRip branchLoop
  obtain rfl := switch.toLoaded.unique switchSteps
  have padLoaded : ImageLoaded base padStart := fun j hj => by rw [switchMem]; exact testLoaded j hj
  have padRegs (r : GPR) (no8 : r ≠ .r8) (no11 : r ≠ .r11) (noD : r ≠ .rdx) :
      padStart.regs.get r = s.regs.get r := by
    rw [switchRegs, Regs.get_set_ne _ _ _ _ no11.symm, Regs.get_set_ne _ _ _ _ no8.symm,
      Regs.get_set_ne _ _ _ _ noD.symm, testRegs, dataResult.preserved r noD no8]
  have padSource : padStart.regs.get .rdx = s.regs.get .rsp := by
    rw [switchRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r11 ≠ .rdx),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ .rdx), Regs.get_set_same, testRegs,
      dataResult.preserved .rsp (by decide) (by decide)]
  have padCount : padStart.regs.get .r8 = BitVec.ofNat 64 padBlocks := by
    rw [switchRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r11 ≠ .r8), Regs.get_set_same,
      testRegs, dataResult.preserved .r11 (by decide) (by decide), phase]

  have alignedPool : (s.regs.get .rax).toNat % 16 = 0 := by
    rw [pool, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [constantsOffset, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod]
    omega
  have padPool : padStart.regs.get .rax = _ := (padRegs .rax (by decide) (by decide) (by decide)).trans pool
  have sameXmm (r : XmmReg) : padStart.getXmm r = dataOut.getXmm r := by
    change padStart.xmm.get r = dataOut.xmm.get r
    rw [switchXmm,testXmm]
  let ref := compressBlocks s.mem (s.regs.get .rdx) dataBlocks initial
  have padMask : padStart.getXmm .x8 = shuffleMask := by
    rw [sameXmm,dataResult.mask,mask]
  have padFirst : padStart.getXmm .x1 = abef ref := by
    rw [sameXmm,dataResult.first]
  have padSecond : padStart.getXmm .x2 = cdgh ref := by
    rw [sameXmm,dataResult.second]
  obtain ⟨padActual,padResult⟩ :=
    block_loop base padStart padBlocks ref padBound padLoaded switchLive switchPC branchExit branchLoop aligned
      padCount padPool padMask padFirst padSecond
  obtain rfl := padded.toLoaded.unique padResult.steps
  have endLoaded : ImageLoaded base padOut := fun j hj => by rw [padResult.mem]; exact padLoaded j hj
  obtain ⟨actual,actualSteps,_,_,endRegs,_,endPC⟩ :=
    padding_test base padOut endLoaded padResult.live padResult.rip branchDigest
  obtain rfl := exit.toLoaded.unique actualSteps
  have padSP := padRegs .rsp (by decide) (by decide) (by decide)
  have outSP := (padResult.preserved .rsp (by decide) (by decide)).trans padSP
  have padEntry : LoopEntry base padStart padBlocks :=
    ⟨padLoaded,switchLive,switchPC,padCount,by rw [padRegs _ (by decide) (by decide) (by decide)]; exact alignedPool⟩
  refine ⟨⟨loaded,running,rip,count,alignedPool⟩,padEntry,dataResult.rip,testRip,padResult.rip,?_,
    dataResult.preserved .rsp (by decide) (by decide),?_,padSP,outSP,?_,padSource,
    padRegs _ (by decide) (by decide) (by decide)⟩
  · rw [endPC, padResult.preserved .r11 (by decide) (by decide), switchRegs, Regs.get_set_same, if_pos rfl]
  · rw [testRegs,dataResult.preserved .rsp (by decide) (by decide)]
  · rw [endRegs,outSP]

theorem prepared_loops_trace_eq {base s t out other dataBlocks padBlocks left right}
    (l : ObservedSteps base (preparedLoopsCode dataBlocks padBlocks) s out left)
    (r : ObservedSteps base (preparedLoopsCode dataBlocks padBlocks) t other right)
    (le : PreparedEntry base s dataBlocks padBlocks) (re : PreparedEntry base t dataBlocks padBlocks)
    (dataBound : dataBlocks < 2^64) (padBound : padBlocks < 2^64) (nonempty : 0 < padBlocks)
    (branchExit : canonical (base + 0x37c) = true) (branchLoop : canonical (base + 0xd1) = true)
    (branchDigest : canonical (base + 0x38f) = true) (aligned : base.toNat % 16 = 0)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (data : s.regs.get .rdx = t.regs.get .rdx) :
    left = right := by
  simp only [preparedLoopsCode,List.append_assoc] at l r
  obtain ⟨ld,ldx,more,rfl,ldRun,lrest⟩ := l.splitAt
  obtain ⟨lt,ltx,more,rfl,ltRun,lrest⟩ := lrest.splitAt
  obtain ⟨ls,lsx,more,rfl,lsRun,lrest⟩ := lrest.splitAt
  obtain ⟨lp,lpx,lex,rfl,lpRun,leRun⟩ := lrest.splitAt
  obtain ⟨rd,rdx,more,rfl,rdRun,rrest⟩ := r.splitAt
  obtain ⟨rt,rtx,more,rfl,rtRun,rrest⟩ := rrest.splitAt
  obtain ⟨rs,rsx,more,rfl,rsRun,rrest⟩ := rrest.splitAt
  obtain ⟨rp,rpx,rex,rfl,rpRun,reRun⟩ := rrest.splitAt
  obtain ⟨ldE,lpE,ldPC,ltPC,lpPC,lePC,ldSP,ltSP,lsSP,lpSP,leSP,lPad,lKeys⟩ :=
    prepared_public ldRun ltRun lsRun lpRun leRun le.initial dataBound padBound nonempty
      le.loaded le.running le.rip branchExit branchLoop branchDigest aligned le.count le.phase
      le.pool le.mask le.first le.second
  obtain ⟨rdE,rpE,rdPC,rtPC,rpPC,rePC,rdSP,rtSP,rsSP,rpSP,reSP,rPad,rKeys⟩ :=
    prepared_public rdRun rtRun rsRun rpRun reRun re.initial dataBound padBound nonempty
      re.loaded re.running re.rip branchExit branchLoop branchDigest aligned re.count re.phase
      re.pool re.mask re.first re.second
  have dataEq := block_loop_trace_eq ldRun rdRun ldE rdE dataBound branchExit branchLoop sp data
    (le.pool.trans re.pool.symm)
  have testEq := register_test_trace_eq (r := .r11) (len := 2) (disp := 0xe) ltRun rtRun
    (ldPC.trans rdPC.symm) (by rw [ldSP,rdSP,sp]) (ltPC.trans rtPC.symm) (by rw [ltSP,rtSP,sp])
  have switchEq := padding_switch_trace_eq lsRun rsRun (ltPC.trans rtPC.symm) (by rw [ltSP,rtSP,sp])
    (lpE.pc.trans rpE.pc.symm) (by rw [lsSP,rsSP,sp])
  have padEq := block_loop_trace_eq lpRun rpRun lpE rpE padBound branchExit branchLoop
    (by rw [lsSP,rsSP,sp]) (by rw [lPad,rPad,sp]) (by rw [lKeys,rKeys,le.pool,re.pool])
  have exitEq := register_test_trace_eq (r := .r11) (len := 2) (disp := 0xe) leRun reRun
    (lpPC.trans rpPC.symm) (by rw [lpSP,rpSP,sp]) (lePC.trans rePC.symm) (by rw [leSP,reSP,sp])
  rw [dataEq,testEq,switchEq,padEq,exitEq]

end Crypto.X86_64.SHA
