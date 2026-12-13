import Proofs.X86_64.SHALoopFootprint

namespace Crypto.X86_64.SHA

open X86 EthLib.Cryptography.Hash.Sha256
open Crypto.Reference.ByteLayout (implPaddedBytes)
open Crypto.ARM64.Imported (paddingBlockCount)

def NativeReads (base : Val) (s : Cpu) (data : ByteArray) (p : Val) : Prop :=
  Span (s.regs.get .rdi + 8) 16 p ∨ Span (payloadAddress s) data.size p ∨
  Span (stackBuffer s) 128 p ∨ Span base image.size p ∨ Span (s.regs.get .rsp) 8 p

def NativeWrites (s : Cpu) (p : Val) : Prop :=
  Span (stackBuffer s) 128 p ∨ Span (s.regs.get .rsi) 32 p

private theorem digest_interleave_no_data (i : Instr) (h : i ∈ digestInterleave) (s : Cpu) :
    accessTrace i s = some [] := by
  simp only [digestInterleave, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem native_data_footprint {base s out events data}
    (entry : NativeEntry base s data)
    (run : ObservedSteps base (nativeCallCode data) s out events) :
    BoundedAccesses (NativeReads base s data) (NativeWrites s) events := by
  simp only [nativeCallCode, preparedCallCode, List.append_assoc] at run
  obtain ⟨pad,padEvents,more,rfl,padSteps,rest⟩ := run.splitAt
  obtain ⟨init,initEvents,more,rfl,initSteps,rest⟩ := rest.splitAt
  obtain ⟨middle,bodyEvents,more,rfl,bodySteps,rest⟩ := rest.splitAt
  obtain ⟨store,packEvents,retEvents,rfl,packSteps,retSteps⟩ := rest.splitAt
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
  obtain ⟨computed,repacked,_,_,_,storeRegs,_,_⟩ :=
    digest_interleave_loaded base middle h middleLoaded live pc poolAligned sameMask hash1 hash2
  obtain rfl := packSteps.toLoaded.unique repacked
  have rsp : store.regs.get .rsp + 0x88 = s.regs.get .rsp := by
    rw [storeRegs, keep .rsp (by decide) (by decide) (by decide), stack, stackBuffer, BitVec.sub_add_cancel]
  have rsi : store.regs.get .rsi = s.regs.get .rsi := by
    rw [storeRegs, keep .rsi (by decide) (by decide) (by decide), dst]
  obtain ⟨pos,padBound⟩ := Crypto.ARM64.Imported.paddingBlockCount_bounds data
  have dataBound := entry.limit
  have blockAccess := prepared_loops_data_footprint bodySteps Spec.initial (by omega) (by omega)
    pos initCode initLive initPc entry.blockExit entry.blockBack entry.serialize entry.baseAligned
    count phase pool initMask init1 init2
  have table (p : Val) (hit : Span (base + BitVec.ofNat 64 constantsOffset) 256 p) : Span base image.size p := by
    obtain ⟨j,jh,where_⟩ := hit
    have fit : constantsOffset + 256 ≤ image.size := by decide +kernel
    exact ⟨constantsOffset+j,by omega,by rw [where_, BitVec.ofNat_add, BitVec.add_assoc]⟩
  refine ((padding_data_footprint padSteps entry).weaken ?_ (fun _ h => .inl h)).append
    (((initial_state_data_footprint initSteps ready.code ready.pc entry.baseAligned ready.indexAligned).weaken
      (fun _ h => .inr (.inr (.inr (.inl h)))) (fun _ h => h.elim)).append
      (BoundedAccesses.append ?_
        ((packSteps.noData_bounded digest_interleave_no_data).append
          ((digest_return_data_footprint retSteps).weaken ?_ ?_))))
  · intro p hit
    rcases hit with hd | data
    · exact .inl hd
    · exact .inr (.inl data)
  · intro e he a ha p hit
    obtain ⟨read,access⟩ := blockAccess e he a ha
    simp only [read, Bool.false_eq_true, if_false]
    rcases access p hit with (⟨j,hj,where_⟩ | constant) | (⟨j,hj,where_⟩ | constant)
    · exact .inr (.inl ⟨j,by omega,by simpa only [payload] using where_⟩)
    · exact .inr (.inr (.inr (.inl (table p constant))))
    · exact .inr (.inr (.inl ⟨j,by omega,by simpa only [stack] using where_⟩))
    · exact .inr (.inr (.inr (.inl (table p constant))))
  · intro p hit
    rw [rsp] at hit
    exact .inr (.inr (.inr (.inr hit)))
  · intro p hit
    rw [rsi] at hit
    exact .inr hit

theorem native_observed_data_footprint {base s data out events} (entry : NativeEntry base s data)
    (run : runObserved base (nativeCallCode data).length s = some (out,events))
    (code : events.map Event.instruction = nativeCallCode data) :
    BoundedAccesses (NativeReads base s data) (NativeWrites s) events := by
  have executed := runObserved.toSteps run
  rw [code] at executed
  exact native_data_footprint entry executed

end Crypto.X86_64.SHA
