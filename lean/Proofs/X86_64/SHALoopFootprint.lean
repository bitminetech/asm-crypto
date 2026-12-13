import Proofs.X86_64.SHABlockFootprint

namespace Crypto.X86_64.SHA

open X86 EthLib.Cryptography.Hash.Sha256

private theorem block_test_noData (i : Instr) (h : i ∈ blockTest) (s : Cpu) :
    accessTrace i s = some [] := by
  simp only [blockTest, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> rfl

private theorem advanced_noData (i : Instr) (h : i ∈ advanceLoop) (s : Cpu) :
    accessTrace i s = some [] := by
  simp only [advanceLoop, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

private theorem ObservedSteps.compressionState {base code s out events}
    (run : ObservedSteps base code s out events)
    (allowed : code.all (fun i => blockOp i.op) = true)
    (aligned : (s.regs.get .rax).toNat % 16 = 0) (live : s.stopped = false) :
    out.stopped = false ∧ out.regs = s.regs ∧ out.mem = s.mem ∧
      out.rip = s.rip + BitVec.ofNat 64 (code.map Instr.len).sum := by
  induction run with
  | done => exact ⟨live,rfl,rfl,by simp⟩
  | @step i code s mid out a events fetched executed _ _ ih =>
    have forms : blockOp i.op = true ∧ code.all (fun i => blockOp i.op) = true := by
      simpa only [List.all_cons, Bool.and_eq_true] using allowed
    have ran : X86.step i s = mid := by simpa [stepLoaded, live, fetched, guard] using executed
    have info := block_op_step i.op i.len s live aligned forms.1
    change (X86.step i s).stopped = false ∧ (X86.step i s).regs = s.regs ∧
      (X86.step i s).mem = s.mem ∧ (X86.step i s).rip = s.rip + BitVec.ofNat 64 i.len at info
    rw [ran] at info
    obtain ⟨ok,regs,mem,pc⟩ := ih forms.2 (by rw [info.2.1]; exact aligned) info.1
    refine ⟨ok,regs.trans info.2.1,mem.trans info.2.2.1,?_⟩
    rw [pc, info.2.2.2, List.map_cons, List.sum_cons, BitVec.ofNat_add, BitVec.add_assoc]

def LoopFootprint (n : Nat) (block keys : Val) (p : Val) : Prop :=
  (∃ j < 64 * n, p = block + BitVec.ofNat 64 j) ∨
  (∃ j < 256, p = keys + BitVec.ofNat 64 j)

theorem block_loop_data_footprint {base s out events n}
    (run : ObservedSteps base (blockLoopCode n) s out events)
    (loaded : ImageLoaded base s) (live : s.stopped = false) (rip : s.rip = base + 0xd1)
    (exit : canonical (base + 0x37c) = true) (back : canonical (base + 0xd1) = true)
    (aligned : (s.regs.get .rax).toNat % 16 = 0) (pool : s.regs.get .rax = keys + 128)
    (count : s.regs.get .r8 = BitVec.ofNat 64 n) (bound : n < 2^64) :
    ∀ e ∈ events, ∀ a ∈ e.observation.accesses, a.write = false ∧
      ∀ p, DataByte a p → LoopFootprint n (s.regs.get .rdx) keys p := by
  induction n generalizing s events with
  | zero =>
    intro e member a accessed
    rw [run.noData block_test_noData e member] at accessed
    simp at accessed
  | succ n ih =>
    rw [blockLoopCode, List.append_assoc, List.append_assoc] at run
    obtain ⟨testEnd,testEvents,rem,rfl,test,rest⟩ := run.splitAt
    obtain ⟨compEnd,compEvents,rem,rfl,comp,rest⟩ := rest.splitAt
    obtain ⟨stepEnd,stepEvents,tailEvents,rfl,advanced,tail⟩ := rest.splitAt
    obtain ⟨top,topSteps,topLive,topMem,topRegs,_,topPC⟩ := blocks_test base s loaded live rip exit
    have same := test.toLoaded.unique topSteps
    subst top
    have topPC : testEnd.rip = base + 0xda := by
      rw [topPC, if_neg]
      rw [count]
      intro h
      have zero := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at zero
      change n + 1 = 0 at zero
      omega
    have topAligned : (testEnd.regs.get .rax).toNat % 16 = 0 := by rw [topRegs]; exact aligned
    have topLoaded : ImageLoaded base testEnd := fun j hj => by rw [topMem]; exact loaded j hj
    obtain ⟨compLive,compRegs,compMem,compPC⟩ := comp.compressionState block_op_allowed topAligned topLive
    have compPC : compEnd.rip = base + 0x370 := by
      rw [compPC, topPC]
      change base + BitVec.ofNat 64 0xda + BitVec.ofNat 64 (compressionInstructions.map Instr.len).sum = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, compression_decodes.2.2]
      rfl
    have compLoaded : ImageLoaded base compEnd := fun j hj => by rw [compMem]; exact topLoaded j hj
    obtain ⟨advancedOut,advancedSteps,stepLive,stepMem,stepRegs,_,stepPC⟩ :=
      advance_loop base compEnd compLoaded compLive compPC back
    have sameAdvanced := advanced.toLoaded.unique advancedSteps
    subst advancedOut
    have nextSource : stepEnd.regs.get .rdx = s.regs.get .rdx + 64 := by
      rw [stepRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ .rdx), Regs.get_set_same, compRegs, topRegs]
    have nextCount : stepEnd.regs.get .r8 = BitVec.ofNat 64 n := by
      rw [stepRegs, Regs.get_set_same, compRegs, topRegs, count, BitVec.ofNat_add]
      change BitVec.ofNat 64 n + 1#64 - 1#64 = _
      rw [BitVec.add_sub_cancel]
    have nextRax : stepEnd.regs.get .rax = s.regs.get .rax := by
      rw [stepRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ .rax),
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rax), compRegs, topRegs]
    have nextLoaded : ImageLoaded base stepEnd := fun j hj => by rw [stepMem]; exact compLoaded j hj
    intro e member a h
    repeat rw [List.mem_append] at member
    rcases member with hTest | hComp | hAdvance | hTail
    · rw [test.noData block_test_noData e hTest] at h
      simp at h
    · obtain ⟨read,side⟩ := compression_reads_in_block_or_constants comp topAligned (by rw [topRegs]; exact pool) e hComp a h
      refine ⟨read,fun p hit => ?_⟩
      rcases side p hit with ⟨j,hj,where_⟩ | side
      · exact .inl ⟨j,by omega,by simpa only [topRegs] using where_⟩
      · exact .inr side
    · rw [advanced.noData advanced_noData e hAdvance] at h
      simp at h
    · obtain ⟨reads,side⟩ := ih tail nextLoaded stepLive stepPC
        (by rw [nextRax]; exact aligned) (by rw [nextRax]; exact pool) nextCount (by omega) e hTail a h
      refine ⟨reads,fun p hit => ?_⟩
      rcases side p hit with ⟨j,hj,where_⟩ | side
      · refine .inl ⟨64+j,by omega,?_⟩
        rw [where_, nextSource, BitVec.ofNat_add, BitVec.add_assoc]
        rfl
      · exact .inr side

private theorem padding_test_noData (i : Instr) (h : i ∈ paddingTest) (s : Cpu) :
    accessTrace i s = some [] := by
  simp only [paddingTest, registerTest, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> rfl

private theorem padding_switch_noData (i : Instr) (h : i ∈ paddingSwitch) (s : Cpu) :
    accessTrace i s = some [] := by
  simp only [paddingSwitch, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem prepared_loops_data_footprint {base s out events dataBlocks padBlocks}
    (run : ObservedSteps base (preparedLoopsCode dataBlocks padBlocks) s out events)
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
    ∀ e ∈ events, ∀ a ∈ e.observation.accesses, a.write = false ∧
      ∀ p, DataByte a p →
        LoopFootprint dataBlocks (s.regs.get .rdx) (base + BitVec.ofNat 64 constantsOffset) p ∨
        LoopFootprint padBlocks (s.regs.get .rsp) (base + BitVec.ofNat 64 constantsOffset) p := by
  simp only [preparedLoopsCode, List.append_assoc] at run
  obtain ⟨dataOut,dataTrace,rem,rfl,data,rest⟩ := run.splitAt
  obtain ⟨padTest,testTrace,rem,rfl,test,rest⟩ := rest.splitAt
  obtain ⟨padStart,switchTrace,rem,rfl,switch,rest⟩ := rest.splitAt
  obtain ⟨padOut,padTrace,exitTrace,rfl,padded,exit⟩ := rest.splitAt
  obtain ⟨dataActual,dataResult⟩ :=
    block_loop base s dataBlocks initial dataBound loaded running rip branchExit branchLoop aligned count pool mask first second
  obtain rfl := data.toLoaded.unique dataResult.steps
  have dataLoaded : ImageLoaded base dataOut := fun j hj => by rw [dataResult.mem]; exact loaded j hj
  obtain ⟨testActual,testSteps,testLive,testMem,testRegs,_,testPC⟩ :=
    padding_test base dataOut dataLoaded dataResult.live dataResult.rip branchDigest
  obtain rfl := test.toLoaded.unique testSteps
  have nonzero : dataOut.regs.get .r11 ≠ 0 := by
    rw [dataResult.preserved _ (by decide) (by decide), phase]
    intro h
    have zero := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt padBound] at zero
    change padBlocks = 0 at zero
    omega
  have testRip : padTest.rip = base + 0x381 := by rw [testPC, if_neg nonzero]
  have testLoaded : ImageLoaded base padTest := fun j hj => by rw [testMem]; exact dataLoaded j hj
  obtain ⟨switchActual,switchSteps,switchLive,switchMem,switchRegs,_,switchPC⟩ :=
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
  have normalPool : s.regs.get .rax = base + BitVec.ofNat 64 constantsOffset + 128 := by
    rw [pool, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have alignedPool : (s.regs.get .rax).toNat % 16 = 0 := by
    rw [pool, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [constantsOffset, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod]
    omega
  have memberData := block_loop_data_footprint data loaded running rip branchExit branchLoop alignedPool normalPool count dataBound
  have memberPad := block_loop_data_footprint padded padLoaded switchLive switchPC branchExit branchLoop
    (by rw [padRegs _ (by decide) (by decide) (by decide)]; exact alignedPool)
    (by rw [padRegs _ (by decide) (by decide) (by decide)]; exact normalPool) padCount padBound
  intro e member a h
  repeat rw [List.mem_append] at member
  rcases member with dataMember | testMember | switchMember | padMember | exitMember
  · obtain ⟨read,within⟩ := memberData e dataMember a h
    exact ⟨read,fun p h => .inl (within p h)⟩
  · rw [test.noData padding_test_noData e testMember] at h
    simp at h
  · rw [switch.noData padding_switch_noData e switchMember] at h
    simp at h
  · obtain ⟨read,within⟩ := memberPad e padMember a h
    exact ⟨read,fun p h => .inr (by simpa only [padSource] using within p h)⟩
  · rw [exit.noData padding_test_noData e exitMember] at h
    simp at h

end Crypto.X86_64.SHA
