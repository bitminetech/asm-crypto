import Proofs.X86_64.SHAScheduled
import Proofs.X86_64.SHAPublicGates

namespace Crypto.X86_64.SHA

open X86 EthLib.Cryptography.Hash.Sha256
open Crypto.Reference.ByteLayout (implPaddedBytes)
open Crypto.ARM64.Imported (paddingBlockCount)

private theorem call_public {base s pad init middle store data a b c d}
    (entry : NativeEntry base s data)
    (padSteps : ObservedSteps base (paddingCode data) s pad a)
    (initSteps : ObservedSteps base readInitialState pad init b)
    (bodySteps : ObservedSteps base (preparedLoopsCode (data.size / 64) (paddingBlockCount data)) init middle c)
    (packSteps : ObservedSteps base digestInterleave middle store d) :
    PaddingReady base s pad data ∧
    Nonempty (PreparedEntry base init (data.size / 64) (paddingBlockCount data)) ∧
    init.regs.get .rsp = stackBuffer s ∧ init.regs.get .rdx = payloadAddress s ∧
    middle.regs.get .rsp = stackBuffer s ∧ middle.rip = base + 0x38f ∧
    store.rip = base + 0x3b1 ∧ store.regs.get .rsp = stackBuffer s ∧
    store.regs.get .rsi = s.regs.get .rsi := by
  obtain ⟨computed,paddingRun,ready⟩ := padding_loaded base s data entry
  obtain rfl := padSteps.toLoaded.unique paddingRun
  obtain ⟨computed,initRun,initPc,initLive,initMem,initRegs,init1,init2,initMask⟩ :=
    init_loaded base pad ready.code ready.live ready.pc entry.baseAligned ready.indexAligned
  obtain rfl := initSteps.toLoaded.unique initRun
  have stack : init.regs.get .rsp = stackBuffer s := by simp [initRegs, ready.stack, Regs.get_set_ne]
  have dst : init.regs.get .rsi = s.regs.get .rsi := by simp [initRegs, ready.dst, Regs.get_set_ne]
  have payload : init.regs.get .rdx = payloadAddress s := by simp [initRegs, ready.payload, Regs.get_set_ne]
  have count : init.regs.get .r8 = BitVec.ofNat 64 (data.size / 64) := by
    simp [initRegs, ready.count, Regs.get_set_ne]
  have phase : init.regs.get .r11 = BitVec.ofNat 64 (paddingBlockCount data) := by
    simp [initRegs, ready.phase, Regs.get_set_ne]
  have pool : init.regs.get .rax = base + BitVec.ofNat 64 (constantsOffset + 128) := by simp [initRegs]
  have initCode : ImageLoaded base init := by intro j hj; rw [initMem]; exact ready.code j hj
  have initInput (i : Fin data.size) :
      init.mem.read (init.regs.get .rdx + BitVec.ofNat 64 i.val) = (data.get! i.val).toBitVec := by
    rw [initMem, payload, ready.frame _ (entry.payloadFrame i), entry.input]
  have initPad (i : Fin (64 * paddingBlockCount data)) :
      init.mem.read (init.regs.get .rsp + BitVec.ofNat 64 i.val) =
        ((implPaddedBytes data).get! (64 * (data.size / 64) + i.val)).toBitVec := by
    rw [initMem, stack, ← ready.stack]
    exact ready.bytes i
  obtain ⟨computed, ran, pc, live, mem, keep, sameMask, hash1, hash2⟩ :=
    prepared_loops_reference base init data entry.limit initInput initPad initCode initLive initPc
      entry.blockExit entry.blockBack entry.serialize entry.baseAligned count phase pool initMask init1 init2
  obtain rfl := bodySteps.toLoaded.unique ran
  have middleLoaded : ImageLoaded base middle := by intro j hj; rw [mem]; exact initCode j hj
  have poolAligned : (middle.regs.get .rax).toNat % 16 = 0 := by
    rw [keep .rax (by decide) (by decide) (by decide), pool, BitVec.toNat_add, BitVec.toNat_ofNat]
    have aligned := entry.baseAligned
    simp only [constantsOffset, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod]
    omega
  let h := Spec.blocks (Spec.padded data) Spec.initial ((Spec.padded data).size / 64)
  obtain ⟨computed,repacked,storePC,_,_,storeRegs,_,_⟩ :=
    digest_interleave_loaded base middle h middleLoaded live pc poolAligned sameMask hash1 hash2
  obtain rfl := packSteps.toLoaded.unique repacked
  have rsp : store.regs.get .rsp + 0x88 = s.regs.get .rsp := by
    rw [storeRegs, keep .rsp (by decide) (by decide) (by decide), stack, stackBuffer, BitVec.sub_add_cancel]
  have rsi : store.regs.get .rsi = s.regs.get .rsi := by
    rw [storeRegs, keep .rsi (by decide) (by decide) (by decide), dst]

  exact ⟨ready,⟨⟨Spec.initial,initCode,initLive,initPc,count,phase,pool,initMask,init1,init2⟩⟩,
    stack,payload,(keep .rsp (by decide) (by decide) (by decide)).trans stack,pc,storePC,
    congrArg (fun r : Regs => r.get .rsp) storeRegs |>.trans
      ((keep .rsp (by decide) (by decide) (by decide)).trans stack),rsi⟩

private theorem same_padding_blocks {data data' : ByteArray} (h : data.size = data'.size) :
    paddingBlockCount data = paddingBlockCount data' := by
  simp only [paddingBlockCount,h]

theorem native_trace_eq {base s t out other data data' left right}
    (entry : NativeEntry base s data) (entry' : NativeEntry base t data')
    (sameInputs : PublicInputs s t) (size : data.size = data'.size)
    (l : ObservedSteps base (nativeCallCode data) s out left)
    (q : ObservedSteps base (nativeCallCode data') t other right)
    (result : NativeResult s out data) (result' : NativeResult t other data') :
    left = right := by
  simp only [nativeCallCode,preparedCallCode,List.append_assoc] at l q
  obtain ⟨lp,lx,more,rfl,padL,lrest⟩ := l.splitAt
  obtain ⟨li,ly,more,rfl,initL,lrest⟩ := lrest.splitAt
  obtain ⟨lb,lz,more,rfl,bodyL,lrest⟩ := lrest.splitAt
  obtain ⟨ls,lu,lv,rfl,packL,retL⟩ := lrest.splitAt
  obtain ⟨rp,rx,more,rfl,padR,rrest⟩ := q.splitAt
  obtain ⟨ri,ry,more,rfl,initR,rrest⟩ := rrest.splitAt
  obtain ⟨rb,rz,more,rfl,bodyR,rrest⟩ := rrest.splitAt
  obtain ⟨rs,ru,rv,rfl,packR,retR⟩ := rrest.splitAt
  obtain ⟨lReady,⟨lEntry⟩,liSP,liSrc,lbSP,lbPC,lsPC,lsSP,lsDst⟩ := call_public entry padL initL bodyL packL
  obtain ⟨rReady,⟨rEntry⟩,riSP,riSrc,rbSP,rbPC,rsPC,rsSP,rsDst⟩ := call_public entry' padR initR bodyR packR
  have stack : stackBuffer s = stackBuffer t := by simp [stackBuffer,sameInputs.stack]
  have phase := same_padding_blocks size
  rw [← size,← phase] at bodyR rEntry
  obtain ⟨pos,padBound⟩ := Crypto.ARM64.Imported.paddingBlockCount_bounds data
  have dataBound := entry.limit
  rw [padding_trace_eq entry entry' sameInputs size padL padR,
    initial_state_trace_eq initL initR lReady.code lReady.pc rReady.pc entry.baseAligned lReady.indexAligned
      (by rw [lReady.stack,rReady.stack,stack]),
    prepared_loops_trace_eq bodyL bodyR lEntry rEntry (by omega) (by omega) pos
      entry.blockExit entry.blockBack entry.serialize entry.baseAligned (by rw [liSP,riSP,stack])
      (by rw [liSrc,riSrc,sameInputs.payload]),
    digest_interleave_trace_eq packL packR (lbPC.trans rbPC.symm) (by rw [lbSP,rbSP,stack]),
    digest_return_trace_eq retL retR (lsPC.trans rsPC.symm) (by rw [lsSP,rsSP,stack])
      (by rw [lsDst,rsDst,sameInputs.digest]) (by rw [result.pc,result'.pc,sameInputs.returns])
      (by rw [result.stack,result'.stack,sameInputs.stack])]

theorem native_observed_trace_eq {base s t out other data data' left right}
    (entry : NativeEntry base s data) (entry' : NativeEntry base t data')
    (sameInputs : PublicInputs s t) (size : data.size = data'.size)
    (l : runObserved base (nativeCallCode data).length s = some (out,left))
    (r : runObserved base (nativeCallCode data').length t = some (other,right))
    (tape : left.map Event.instruction = nativeCallCode data)
    (tape' : right.map Event.instruction = nativeCallCode data')
    (result : NativeResult s out data) (result' : NativeResult t other data') :
    left = right := by
  have leftRun := runObserved.toSteps l
  have rightRun := runObserved.toSteps r
  rw [tape] at leftRun
  rw [tape'] at rightRun
  exact native_trace_eq entry entry' sameInputs size leftRun rightRun result result'


/-- The two original calls may contain different messages of the same length,
and the two environments may resume at every instruction independently.
Their exact instruction, SP, PC and effective-address observations agree. -/
theorem native_scheduled_noninterference {base s t message message' extent extent' authority authority'}
    (entry : CallerEntry base s message extent authority) (entry' : CallerEntry base t message' extent' authority')
    (sameInputs : PublicInputs s t) (size : message.bytes.size = message'.bytes.size)
    (env : Environment (protectedBytes base s extent)) (env' : Environment (protectedBytes base t extent'))
    (tick tick' : Nat) (cost : Event → Nat) :
    ∃ l r left right,
      runScheduled base env (nativeCallCode message.bytes).length tick s = some (l,left) ∧
      runScheduled base env' (nativeCallCode message'.bytes).length tick' t = some (r,right) ∧
      left = right ∧ (left.map cost).sum = (right.map cost).sum := by
  obtain ⟨l,left,ls,serialL,_⟩ := native_scheduled_first_return entry env tick
  obtain ⟨r,right,rs,serialR,_⟩ := native_scheduled_first_return entry' env' tick'
  obtain ⟨serialLeft,lRun,lTape,lResult⟩ := serialL
  obtain ⟨serialRight,rRun,rTape,rResult⟩ := serialR
  have equality := native_observed_trace_eq entry.native entry'.native sameInputs size lRun rRun lTape rTape lResult rResult
  exact ⟨l,r,left,right,ls,rs,equality,congrArg (fun events => (events.map cost).sum) equality⟩

end Crypto.X86_64.SHA
