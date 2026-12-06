import Proofs.SHA512OneShot.X86FinalCompressionTrace
import Proofs.SHA512OneShot.X86ClearTrace
import Proofs.SHA512OneShot.X86PadBranchTrace

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (read64_write64)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText)
open Crypto.Reference.SHA512Digest (firstPadBlock)

private def tailLength (m : Crypto.Reference.ByteList) : Nat :=
  ((BitVec.ofNat 64 m.bytes.size) &&& 127#64).toNat

private structure ExtraSetup (base : Val) (auth : Authority) (s pad : Cpu) : Prop where
  site : CompressionSite (base + 400#64) auth (chooseLength pad) 73
  stack : (chooseLength pad).regs.get .rsp = s.regs.get .rsp - 328#64
  canTarget : canonical ((chooseLength pad).rip + 16#64 + 183#64) = true
  entry : FinalCompressionEntry base s (extraEntry pad)
  returnPC : (extraEntry pad).mem.readSize .q ((extraEntry pad).regs.get .rsp) = base + 489#64
  returnBuffer : ∀ block, CompressorInput (extraEntry pad) [block] →
    (extraReturned pad).regs.get .r12 = s.regs.get .rsp - 192#64

set_option maxRecDepth 8192 in
private theorem extraSetup {base s m extent auth} (call : CallerEntry base s m extent auth)
    (long : 112 ≤ tailLength m) (text : loaded finalImage (base + 400#64) (chooseLength (callerPadded s m))) :
    ExtraSetup base (logicalAuthority base s m extent) s (callerPadded s m) := by
  let pad := callerPadded s m
  let branch := chooseLength pad
  let u := extraEntry pad
  let count := BitVec.ofNat 64 m.bytes.size
  have data := callerFinalizeSite call
  have registers := callerPadRegisters call
  have args := (callerOptionalBlock call).operands
  have view := padBranch_effect pad count args.live args.len args.short
  have pc : branch.rip = base + 473#64 := by
    rw [show branch.rip = _ from view.cursor, if_neg (show ¬ (count &&& 127#64).toNat < 112 from Nat.not_lt_of_ge long),
      show pad.rip = _ from (callerPaddedResult call).cursor, data.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have stack : branch.regs.get .rsp = s.regs.get .rsp - 328#64 := view.stack.trans (registers.stack.trans data.stack)
  have ctx : branch.regs.get .rbx = s.regs.get .rsp - 264#64 := view.context.trans (registers.context.trans data.context)
  have buffer : branch.regs.get .r12 = s.regs.get .rsp - 192#64 := by
    rw [show branch.regs.get .r12 = _ from view.buffer, show pad.regs.get .r12 = _ from registers.buffer, data.context]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have target : branch.rip + 16#64 + 183#64 = base + 672#64 := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have canTarget : canonical (branch.rip + 16#64 + 183#64) = true := by
    rw [target]
    simpa using ((codeAuthority call blockImage 672 (by decide +kernel)).code 0 (by decide +kernel)).1
  have native := finalCall_effect branch 183#64 view.live canTarget
  refine ⟨⟨text, codeAuthority call finalImage 400 (by decide +kernel), ?_, view.live, ?_⟩, stack, canTarget,
    finalCompression_entry native target stack ctx buffer, ?_, ?_⟩
  · rw [pc, BitVec.add_assoc]; rfl
  · intro j fit
    rw [stack, BitVec.sub_sub]
    exact frameByte_write call 336 j (by decide) (by omega)
  · rw [show u.mem = _ from native.memory, show u.regs.get .rsp = _ from native.stack,
      read64_write64, pc, BitVec.add_assoc]; rfl
  · intro block ready
    have result := runCompressor_result u [block] ready
    exact (result.saved 2).trans (native.ptr.trans buffer)

private theorem zeroIndexPlacement {base auth s} (pc : s.rip = base + 89#64)
    (text : loaded finalImage base s) (code : Crypto.Poly1305.X86_64.CodeAuthority finalImage base auth)
    (live : s.ms = none) : FinalAccess base auth s [clearIndex] :=
  fragmentPlacement_fromText (off := 89) (by decide +kernel) pc text code
    ⟨⟨[], rfl, by simp⟩, trivial⟩ (by change (step clearIndex s).ms = none; rw [clearIndex_data s live]; exact live)

private theorem indexReplay {base auth s code es}
    (r : MachineSeedReplay seedDecode finalImage (base + 400#64) auth s code es (run [clearIndex] s)) :
    LinkedReplay base auth s es (step clearIndex s) :=
  LinkedReplay.fromScalar (finalFetch base) r

set_option maxRecDepth 8192 in
theorem callerExtra_trace {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (size : m.bytes.size = n.bytes.size)
    (textS : loaded finalImage (base + 400#64) (callerPadded s m))
    (textT : loaded finalImage (base + 400#64) (callerPadded t n))
    (blockS : loaded blockImage (base + 672#64) (callerPadded s m))
    (blockT : loaded blockImage (base + 672#64) (callerPadded t n)) :
    ∃ es, LinkedReplay base (logicalAuthority base s m extentS) (callerPadded s m) es (callerPreparedLength s m) ∧
      LinkedReplay base (logicalAuthority base t n extentT) (callerPadded t n) es (callerPreparedLength t n) ∧
      es.length ≤ 10110 := by
  let p := callerPadded s m
  let q := callerPadded t n
  obtain ⟨_, branchS, branchT, branchLen⟩ := callerPadBranch_trace left right sp textS textT
  have same : tailLength m = tailLength n := by simp [tailLength, size]
  by_cases short : tailLength m < 112
  · have retS := (callerPreparedLength_eq left).trans (if_pos short)
    have retT := (callerPreparedLength_eq right).trans (if_pos (show tailLength n < 112 from same ▸ short))
    exact ⟨_, retS.symm ▸ branchS, retT.symm ▸ branchT, by omega⟩
  have longS : 112 ≤ tailLength m := by omega
  have longT : 112 ≤ tailLength n := same ▸ longS
  have fS := codeAuthority left finalImage 400 (by decide +kernel)
  have fT := codeAuthority right finalImage 400 (by decide +kernel)
  have cS := codeAuthority left blockImage 672 (by decide +kernel)
  have cT := codeAuthority right blockImage 672 (by decide +kernel)
  have u := extraSetup left longS (branchS.keepsText textS fS)
  have v := extraSetup right longT (branchT.keepsText textT fT)
  obtain ⟨_, callS, callT, callLen⟩ := finalDispatch_trace u.site v.site extraDispatchEncoding
    (by decide +kernel) (by decide) (u.stack.trans (by rw [sp, v.stack])) u.canTarget v.canTarget
  have coreS := (callerOptionalBlock left).operands.compressed longS
  have coreT := (callerOptionalBlock right).operands.compressed longT
  have invokedS : LinkedReplay base (logicalAuthority base s m extentS) p _ (extraEntry p) := branchS.append callS
  have invokedT : LinkedReplay base (logicalAuthority base t n extentT) q _ (extraEntry q) := branchT.append callT
  obtain ⟨_, compressorS, compressorT, comprLen⟩ := finalCompression_trace left right sp _ _
    u.entry v.entry coreS coreT (invokedS.keepsText blockS cS) (invokedT.keepsText blockT cT)
  have traceS := invokedS.append compressorS
  have traceT := invokedT.append compressorT
  have outS := runCompressor_result (extraEntry p) [firstPadBlock m.bytes.data] coreS
  have outT := runCompressor_result (extraEntry q) [firstPadBlock n.bytes.data] coreT
  have pcS : (extraReturned p).rip = base + 400#64 + 89#64 :=
    outS.cursor.trans (u.returnPC.trans (by rw [BitVec.add_assoc]; rfl))
  have pcT : (extraReturned q).rip = base + 400#64 + 89#64 :=
    outT.cursor.trans (v.returnPC.trans (by rw [BitVec.add_assoc]; rfl))
  have indexObs : blockObservation [clearIndex] (extraReturned p) = blockObservation [clearIndex] (extraReturned q) := by
    change [( (extraReturned p).rip, clearIndex, [])] = [((extraReturned q).rip, clearIndex, [])]
    rw [pcS, pcT]
  obtain ⟨_, indexS, indexT⟩ := seedReplay_matched
    (zeroIndexPlacement pcS (traceS.keepsText textS fS) fS outS.live)
    (zeroIndexPlacement pcT (traceT.keepsText textT fT) fT outT.live) indexObs
  have indexNativeS : LinkedReplay base (logicalAuthority base s m extentS) (extraReturned p) _ (afterClearIndex p) :=
    indexReplay indexS
  have indexNativeT : LinkedReplay base (logicalAuthority base t n extentT) (extraReturned q) _ (afterClearIndex q) :=
    indexReplay indexT
  have clearAdmission {x msgs extent auth} (call : CallerEntry base x msgs extent auth) (r : Cpu)
      (pc : r.rip = base + 400#64 + 89#64) (live : r.ms = none) (buf : r.regs.get .r12 = x.regs.get .rsp - 192#64)
      (text : loaded finalImage (base + 400#64) (step clearIndex r)) :
      ClearMemory (base + 400#64) (logicalAuthority base x msgs extent) (step clearIndex r) := by
    have shape := clearIndex_data r live
    refine ⟨text, codeAuthority call finalImage 400 (by decide +kernel), ?_, ?_, ?_, ?_⟩
    · rw [shape, pc, BitVec.add_assoc]; rfl
    · rw [shape]; exact live
    · rw [shape]; exact Regs.get_set_same r.regs .rcx 0#64
    · intro j fit
      rw [shape, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .r12), buf]
      exact frameByte_write call 192 j (by decide) (by omega)
  have clearS := clearAdmission left _ pcS outS.live (u.returnBuffer _ coreS) ((traceS.append indexNativeS).keepsText textS fS)
  have clearT := clearAdmission right _ pcT outT.live (v.returnBuffer _ coreT) ((traceT.append indexNativeT).keepsText textT fT)
  have indexKeeps (x : Cpu) (live : x.ms = none) :
      (step clearIndex x).regs.get .r12 = x.regs.get .r12 := by
    rw [clearIndex_data x live]
    exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .r12)
  have eqBuf := (u.returnBuffer _ coreS).trans
    ((congrArg (fun x : Val => x - 192#64) sp).trans (v.returnBuffer _ coreT).symm)
  have sameBuf : (afterClearIndex p).regs.get .r12 = (afterClearIndex q).regs.get .r12 :=
    (indexKeeps _ outS.live).trans (eqBuf.trans (indexKeeps _ outT.live).symm)
  obtain ⟨_, _, clearRunS, clearRunT, clearLen⟩ := clearPrefix_matched clearS clearT sameBuf 14 (by decide)
  have retS := (callerPreparedLength_eq left).trans (if_neg short)
  have retT := (callerPreparedLength_eq right).trans (if_neg (show ¬tailLength n < 112 from same ▸ short))
  refine ⟨_, retS.symm ▸ (traceS.append indexNativeS).append (LinkedReplay.fromScalar (finalFetch base) clearRunS),
    retT.symm ▸ (traceT.append indexNativeT).append (LinkedReplay.fromScalar (finalFetch base) clearRunT), ?_⟩
  simp only [List.length_append, branchLen, callLen, clearLen, indexS.event_count]
  change 4 + 4 + _ + 1 + (4 * 14) ≤ 10110
  omega

end Crypto.SHA512OneShot.X86_64
