import Proofs.HKDFSHA256.X86ExpandProfileGrants

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlices_disjoint frame_base_end)
open Crypto.HMACSHA256.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

theorem ProfileExpandCaller.normalize_key {fast os base au s b prk info len ready}
    (c : ProfileExpandCaller fast os base au s b prk info len)
    (loaded : expand.Loaded (routineAddress base expand) ready.mem.read)
    (preflight : Preflight base b s ready prk info len) (ok : expandStatus b prk info len = 0) :
    ∃ out trace, LinkedExecution base (expandProfileAuthority fast os base b s au)
      ready (rangeEvents keyCallCode ready) (expandKeyState base ready) ∧
      EntryKeyPath fast os (routineAddress base key) (expandKeyState base ready) prk b.prk.bytes au trace out ∧
      NestedScope (profileKeyScope fast os (routineAddress base key) (expandKeyState base ready) b.prk.bytes)
        (expandProfileScope fast os base b s) ∧
      (∀ p, ¬ (expandProfileScope fast os base b s).exclusive p → out.mem.read p = (expandKeyState base ready).mem.read p) ∧
      KeyResult base b s out prk info len := by
  let l := c.localMemory
  let depth := expandCalleeSpan fast
  have atCall := preflight.next
  rw [ok] at atCall
  obtain ⟨pc, params, count⟩ := atCall
  let called := expandKeyState base ready
  have args := make_key_arguments (base := base) params preflight.sp preflight.live preflight.direction
  have atKey : canonical (routineAddress base key) = true := by
    have hit := caller_region_contains_offset _ c.keyValid 0 (show 0 < (Crypto.HMACSHA256.KeyProfile.x86Key os fast).image.size by
      cases os <;> cases fast <;> decide +kernel)
    exact c.code_canonical (.inr (.inl (by simpa only [expandProfileKeyText, profileKeyText, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit)))
  have run := expand_key_fetched ready pc preflight.live preflight.direction loaded l.text atKey
    (preflight.sp.symm ▸ l.call_push)
  have pushOutside (p : Val) (off : ¬ (regionSlice b.stack depth 8).Contains p) :
      called.mem.read p = ready.mem.read p := by
    rw [args.memory]
    apply store64_outside
    have away := caller_outside_delta _ (l.slice_valid depth 8 (by try dsimp [depth]; omega)) p off
    rw [show depth = expandCalleeSpan fast + 0 from rfl, l.call_slot] at away
    exact away
  have proOutside (p : Val) (off : ¬ (savedFrame s).Contains p) :
      ready.mem.read p = s.mem.read p := by
    rw [preflight.memory]
    exact frame_saved_outside .hkdfExpand s p (caller_outside_delta _ l.saved_valid p off)
  have outside (p : Val) (off : ¬ b.stack.Contains p) : called.mem.read p = s.mem.read p :=
    (pushOutside p (fun h => off (l.stack_inside depth 8 (by try dsimp [depth]; omega) h))).trans
      (proOutside p (fun h => off (l.saved_inside p h)))
  have atCall : called.regs.get .rsp = s.regs.get .rsp - 160#64 := by
    rw [args.sp, localStack, BitVec.sub_sub]
    rfl
  have calledPc : called.rip = routineAddress base key := rfl
  obtain ⟨grant, scope⟩ := c.key_resources calledPc args.live args.df args.input args.output atCall args.link outside
  obtain ⟨out, trace, _, ran, returnSp, returnPc, live, df, status, saved, bytes, frame⟩ := entry_key_serial grant
  have work := c.key_frame atCall
  have workFit := expand_key_fits fast
  have block : keyOutput called = regionSlice b.stack (depth + 8) 64 := by
    rw [l.top_slice 8 64 (by decide)]
    change (⟨called.regs.get .rsi, 64⟩ : Region) = _
    rw [args.output]
    rfl
  have regs (r : GPR) (notSP : r ≠ .rsp) (notDst : r ≠ .rsi) :
      called.regs.get r = ready.regs.get r := by
    simp only [called, expandKeyState, Cpu.setRip, Cpu.push, Cpu.setReg, Cpu.writeMem, Value.writeView_q,
      Regs.get_set_ne _ _ _ _ (Ne.symm notSP), Regs.get_set_ne _ _ _ _ (Ne.symm notDst)]
  have sp : out.regs.get .rsp = localStack s := by rw [returnSp, args.sp, BitVec.sub_add_cancel]
  refine ⟨out, trace, run, ran, scope, ?_,
    ⟨returnPc.trans args.link, sp, live, df.trans args.df, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p off
    exact frame p (fun h => off (scope.exclusive p (.inl h))) (fun h => off (scope.exclusive p (.inr h)))
  · exact (saved ⟨1, by decide⟩).trans ((regs _ (by decide) (by decide)).trans params.info)
  · exact (saved ⟨2, by decide⟩).trans ((regs _ (by decide) (by decide)).trans params.scratch)
  · exact (saved ⟨3, by decide⟩).trans ((regs _ (by decide) (by decide)).trans params.output)
  · exact (saved ⟨4, by decide⟩).trans ((regs _ (by decide) (by decide)).trans params.length)
  · exact (saved ⟨0, by decide⟩).trans ((regs _ (by decide) (by decide)).trans count)
  · intro i
    rw [← args.output]
    exact bytes i
  · intro p on
    have hs := l.saved_slice ▸ on
    have away (off n : Nat) (fit : off + n ≤ depth + 112) : ¬ (regionSlice b.stack off n).Contains p := by
      intro hit
      exact regionSlices_disjoint _ off n _ 48 c.valid.stack fit
        (by rw [l.stack_bytes]; try dsimp [depth]; omega) p ⟨hit, hs⟩
    exact (frame p (fun hit => away _ _ (by try dsimp [depth]; omega) (work ▸ hit))
      (fun hit => away _ _ (by omega) (block ▸ hit))).trans
      ((pushOutside p (away _ _ (by omega))).trans (congrArg (fun m : Mem => m.read p) preflight.memory))
  · intro p off
    exact (frame p (fun hit => off (c.stack_before_return (by omega) (work ▸ hit)).1)
      (fun hit => off (c.stack_before_return (by unfold depth; omega) (block ▸ hit)).1)).trans (outside p off)

end Crypto.HKDFSHA256.X86_64
