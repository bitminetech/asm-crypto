import Proofs.SHA512OneShot.X86FinalCompressionTrace
import Proofs.SHA512OneShot.X86CallerDigest
import Proofs.Ed25519PublicKey.X86SHAEmitAdmission

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (read64_write64)
open Crypto.Ed25519.PublicKey.X86_64 (SHAEmitMemory seedSHAEmit_fromMemory)
open Crypto.Reference.SHA512Digest (lastPadBlock)

private structure LastSetup (base : Val) (auth : Authority) (s ready : Cpu) : Prop where
  site : CompressionSite (base + 400#64) auth (finalLengthDone ready) 140
  stack : (finalLengthDone ready).regs.get .rsp = s.regs.get .rsp - 328#64
  canTarget : canonical ((finalLengthDone ready).rip + 16#64 + 116#64) = true
  entry : FinalCompressionEntry base s (lastEntry ready)
  returnPC : (lastEntry ready).mem.readSize .q ((lastEntry ready).regs.get .rsp) = base + 556#64
  returnedHash : ∀ block, CompressorInput (lastEntry ready) [block] →
    (lastReturned ready).regs.get .rbx = s.regs.get .rsp - 264#64
  returnedTarget : ∀ block, CompressorInput (lastEntry ready) [block] →
    (lastReturned ready).regs.get .rbp = s.regs.get .rsi

set_option maxRecDepth 8192 in
private theorem lastSetup {base s m extent auth} (call : CallerEntry base s m extent auth)
    (text : loaded finalImage (base + 400#64) (finalLengthDone (callerPreparedLength s m))) :
    LastSetup base (logicalAuthority base s m extent) s (callerPreparedLength s m) := by
  let ready := callerPreparedLength s m
  let written := finalLengthDone ready
  let u := lastEntry ready
  let count := BitVec.ofNat 64 m.bytes.size
  have shape := callerPreparedLength_site call
  have read := lengthRead_effect ready shape.live count shape.count
  have done := finalLengthStore_effect (finalLengthReady ready) read.live
  have keeps (r : GPR) (a : r ≠ .rax) (d : r ≠ .rdx) : written.regs.get r = ready.regs.get r :=
    length_keepsReg ready shape.live count shape.count r a d
  have pc : written.rip = base + 540#64 := by
    rw [show written.rip = _ from done.pc, read.pc, shape.pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have stack := (keeps .rsp (by decide) (by decide)).trans shape.stack
  have ctx := (keeps .rbx (by decide) (by decide)).trans shape.context
  have buffer : written.regs.get .r12 = s.regs.get .rsp - 192#64 := by
    rw [keeps .r12 (by decide) (by decide), shape.buffer]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have target : written.rip + 16#64 + 116#64 = base + 672#64 := by rw [pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have canTarget : canonical (written.rip + 16#64 + 116#64) = true := by
    rw [target]
    simpa using ((codeAuthority call blockImage 672 (by decide +kernel)).code 0 (by decide +kernel)).1
  have native := finalCall_effect written 116#64 done.live canTarget
  refine ⟨⟨text, codeAuthority call finalImage 400 (by decide +kernel), ?_, done.live, ?_⟩, stack, canTarget,
    finalCompression_entry native target stack ctx buffer, ?_, ?_, ?_⟩
  · rw [pc, BitVec.add_assoc]; rfl
  · intro j fit
    rw [stack, BitVec.sub_sub]
    exact frameByte_write call 336 j (by decide) (by omega)
  · rw [show u.mem = _ from native.memory, show u.regs.get .rsp = _ from native.stack,
      read64_write64, pc, BitVec.add_assoc]; rfl
  · intro block input
    exact ((runCompressor_result u [block] input).saved 0).trans (native.context.trans ctx)
  · intro block input
    exact ((runCompressor_result u [block] input).saved 1).trans
      (native.result.trans ((keeps .rbp (by decide) (by decide)).trans shape.output))

private theorem emitMemory {base s m extent auth r} (call : CallerEntry base s m extent auth)
    (pc : r.rip = base + 556#64) (live : r.ms = none) (hash : r.regs.get .rbx = s.regs.get .rsp - 264#64)
    (output : r.regs.get .rbp = s.regs.get .rsi)
    (text : loaded finalImage (base + 400#64) r) : SHAEmitMemory (base + 400#64) (logicalAuthority base s m extent) r := by
  refine ⟨?_, live, text, codeAuthority call finalImage 400 (by decide +kernel), ?_, ?_⟩
  · rw [pc, BitVec.add_assoc]; rfl
  · intro j fit
    rw [hash]
    exact frameByte_read call 264 j (by decide) (by omega)
  · intro j fit
    rw [output]
    have loc := Crypto.ARM64.Imported.caller_region_contains_offset _ call.memory.digestValid j fit
    exact ⟨call.canonical _ (.inr (.inl loc)), .inl loc⟩

set_option maxRecDepth 8192 in
theorem callerLastCompression_trace {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (dst : s.regs.get .rsi = t.regs.get .rsi)
    (textS : loaded finalImage (base + 400#64) (callerPreparedLength s m))
    (textT : loaded finalImage (base + 400#64) (callerPreparedLength t n))
    (blockS : loaded blockImage (base + 672#64) (callerPreparedLength s m))
    (blockT : loaded blockImage (base + 672#64) (callerPreparedLength t n)) :
    ∃ es, LinkedReplay base (logicalAuthority base s m extentS) (callerPreparedLength s m) es (callerDigestDone s m) ∧
      LinkedReplay base (logicalAuthority base t n extentT) (callerPreparedLength t n) es (callerDigestDone t n) ∧
      es.length ≤ 10100 := by
  let p := callerPreparedLength s m
  let q := callerPreparedLength t n
  obtain ⟨_, lenS, lenT, lenCount⟩ := callerLength_trace left right sp textS textT
  have fS := codeAuthority left finalImage 400 (by decide +kernel)
  have fT := codeAuthority right finalImage 400 (by decide +kernel)
  have cS := codeAuthority left blockImage 672 (by decide +kernel)
  have cT := codeAuthority right blockImage 672 (by decide +kernel)
  have u := lastSetup left (lenS.keepsText textS fS)
  have v := lastSetup right (lenT.keepsText textT fT)
  obtain ⟨_, callS, callT, callCount⟩ := finalDispatch_trace u.site v.site lastDispatchEncoding
    (by decide +kernel) (by decide) (u.stack.trans (by rw [sp, v.stack])) u.canTarget v.canTarget
  have coreS := (callerFinalDigestInput left).compressed
  have coreT := (callerFinalDigestInput right).compressed
  have invokedS : LinkedReplay base (logicalAuthority base s m extentS) p _ (lastEntry p) := lenS.append callS
  have invokedT : LinkedReplay base (logicalAuthority base t n extentT) q _ (lastEntry q) := lenT.append callT
  obtain ⟨_, compressorS, compressorT, comprLen⟩ := finalCompression_trace left right sp _ _
    u.entry v.entry coreS coreT (invokedS.keepsText blockS cS) (invokedT.keepsText blockT cT)
  have traceS := invokedS.append compressorS
  have traceT := invokedT.append compressorT
  have outS := runCompressor_result (lastEntry p) [lastPadBlock m.bytes.data] coreS
  have outT := runCompressor_result (lastEntry q) [lastPadBlock n.bytes.data] coreT
  have us := emitMemory left (outS.cursor.trans u.returnPC) outS.live (u.returnedHash _ coreS)
    (u.returnedTarget _ coreS) (traceS.keepsText textS fS)
  have vt := emitMemory right (outT.cursor.trans v.returnPC) outT.live (v.returnedHash _ coreT)
    (v.returnedTarget _ coreT) (traceT.keepsText textT fT)
  have observe := finalEmit_observedMatch us.live vt.live (us.pc.trans vt.pc.symm)
    ((u.returnedHash _ coreS).trans ((congrArg (fun x : Val => x - 264#64) sp).trans (v.returnedHash _ coreT).symm))
    ((u.returnedTarget _ coreS).trans (dst.trans (v.returnedTarget _ coreT).symm))
  obtain ⟨_, emitS, emitT⟩ := seedReplay_matched (seedSHAEmit_fromMemory us) (seedSHAEmit_fromMemory vt) observe
  refine ⟨_, traceS.append (LinkedReplay.fromScalar (finalFetch base) emitS),
    traceT.append (LinkedReplay.fromScalar (finalFetch base) emitT), ?_⟩
  simp only [List.length_append, lenCount, callCount, emitS.event_count]
  have bound : finalEmitCode.length ≤ 32 := by decide +kernel
  omega

end Crypto.SHA512OneShot.X86_64
