import Proofs.SHA512Blocks.X86OrdinaryPaddingTrace

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (final)

private theorem bufferArgsView (s : Cpu) (live : s.ms = none) :
    let out := digestBuffers s
    out.ms = none ∧ out.rip = s.rip + 6#64 ∧ out.regs.get .rsp = s.regs.get .rsp := by
  simp (config := {decide := true}) [digestBuffers, finalCompressArgs, step, Cpu.stopped, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg,
    Regs.get_set_ne, BitVec.add_assoc]

private theorem shortArgs_observed {s t : Cpu} (aliveS : s.ms = none) (aliveT : t.ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    blockObservation shortArgs s = blockObservation shortArgs t := by
  simp (config := {decide := true}) [shortArgs, storeCount, pointCount, blockObservation,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, aliveS, aliveT, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.setRip,
    Cpu.writeOperand, Cpu.setReg, Cpu.writeMem, Cpu.getReg, Ea.addr, Ea.offset, pc, stack]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2800000 in
theorem ordinaryDigestCallMatched {base s t u v m n extentS extentT a b extra}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : u.ms = none) (liveT : v.ms = none) (pc : u.rip = v.rip)
    (sp : u.regs.get .rsp = v.regs.get .rsp)
    (ds : FinalDigestDispatch base (logicalAuthority base s m extentS) s u extra)
    (dt : FinalDigestDispatch base (logicalAuthority base t n extentT) t v extra)
    (subS : Subcall (digestCore extra u) 1#64) (subT : Subcall (digestCore extra v) 1#64) :
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS) u events (returned 1 (digestCore extra u)) ∧
      LinkedReplay base (logicalAuthority base t n extentT) v events (returned 1 (digestCore extra v)) ∧
      events.length ≤ 10100 := by
  let coreS := digestCore extra u
  let coreT := digestCore extra v
  obtain ⟨_, argsS, argsT, nArgs⟩ := matchedFragment (finalFetch base) ds.buffers dt.buffers
    (ordinaryTwoMoves_observed .rdi .rbx .rsi .r12 liveS liveT pc)
  have buffS := bufferArgsView u liveS
  have buffT := bufferArgsView v liveT
  have argPC := buffS.2.1.trans ((congrArg (· + 6#64) pc).trans buffT.2.1.symm)
  have argSP := buffS.2.2.trans (sp.trans buffT.2.2.symm)
  obtain ⟨_, countS, countT, nCount⟩ := matchedFragment (finalFetch base) ds.countArgs dt.countArgs
    (shortArgs_observed buffS.1 buffT.1 argPC argSP)
  have prepS := singleton_count_prepared (digestBuffers u) buffS.1
  have prepT := singleton_count_prepared (digestBuffers v) buffT.1
  have jumpSP := prepS.2.2.1.trans (argSP.trans prepT.2.2.1.symm)
  have fit : digestCallOffset extra < 2^64 := by cases extra <;> decide +kernel
  obtain ⟨_, callS, callT, nCall⟩ := matchedCall (finalFetch base) ds.call dt.call
    fit (digestCallChecked extra) jumpSP
  have corePC := ds.geometry.pc.trans dt.geometry.pc.symm
  have coreSP := ds.geometry.stack.trans ((congrArg (fun p : Val => p - 336#64) stack).trans dt.geometry.stack.symm)
  have input := ds.geometry.data.trans ((congrArg (fun p : Val => p - 192#64) stack).trans dt.geometry.data.symm)
  have state := ds.geometry.state.trans ((congrArg (fun p : Val => p - 264#64) stack).trans dt.geometry.state.symm)
  have count := ds.geometry.count.trans ((congrArg (fun p : Val => p - 328#64) stack).trans dt.geometry.count.symm)
  obtain ⟨_, events, runS, runT, cost⟩ := subS.publicTrace subT ⟨⟨corePC, coreSP, input⟩, state⟩ count
  have rightRun : BlockReplay coreT.rip (authority coreT (snapshot coreT 1#64)) coreT _ events (returned 1 coreT) :=
    corePC ▸ runT
  have one := linkedCompressor runS ds.geometry.pc (finalCoreAuthority left ds.geometry)
  have two := linkedCompressor rightRun dt.geometry.pc (finalCoreAuthority right dt.geometry)
  refine ⟨_, ((argsS.append countS).append callS).append one, ((argsT.append countT).append callT).append two, ?_⟩
  have buffers : (finalCompressArgs.take 2).length = 2 := by decide +kernel
  have prepare : shortArgs.length = 2 := by decide +kernel
  change events.length ≤ 10040 at cost
  simp only [List.length_append, nArgs, nCount, nCall, buffers, prepare]
  omega

open Crypto.SHA512OneShot.X86_64 (clearIndex clearWordBody clearBranch clearWord clearPrefix clearPrefix_effect)

private def clearEvents (pc buffer index : Val) : List Crypto.X86_64.Event :=
  [(pc, clearWord[0]!, [⟨true, buffer + index, 8⟩]), (pc + 8#64, clearWord[1]!, []),
    (pc + 12#64, clearWord[2]!, []), (pc + 16#64, clearWord[3]!, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem clear_observed (s : Cpu) (live : s.ms = none) :
    blockObservation clearWord s = clearEvents s.rip (s.regs.get .r12) (s.regs.get .rcx) := by
  simp (config := {decide := true}) [blockObservation, clearWord, clearWordBody, clearBranch, clearEvents, bufferIndex,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.writeMem, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Ea.addr, Ea.offset,
    Value.writeView, Value.trunc_q, Scale.toVal, BitVec.add_assoc]


private structure ClearPublic (base : Val) (s : Cpu) (buffer : Val) : Prop where
  pc : s.rip = base + 496#64 + 97#64
  live : s.ms = none
  index : s.regs.get .rcx = 0#64
  bufferEq : s.regs.get .r12 = buffer
  canonicalPC : canonical s.rip = true

set_option maxRecDepth 16384 in
private theorem clearCyclesMatched {base a b s t bufferS bufferT}
    (left : ClearPublic base s bufferS) (right : ClearPublic base t bufferT)
    (buffer : bufferS = bufferT) (n : Nat) (fit : n ≤ 14)
    (permitS : ∀ i < 14, RepairedFinalAccess (base + 496#64) a (clearPrefix s i) clearWord)
    (permitT : ∀ i < 14, RepairedFinalAccess (base + 496#64) b (clearPrefix t i) clearWord) :
    ∃ events, LinkedReplay base a s events (clearPrefix s n) ∧
      LinkedReplay base b t events (clearPrefix t n) ∧ events.length = 4 * n := by
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, rfl⟩
  | succ n ih =>
    obtain ⟨_, p, q, count⟩ := ih (by omega)
    have u := clearPrefix_effect s left.index left.live left.canonicalPC n (by omega)
    have v := clearPrefix_effect t right.index right.live right.canonicalPC n (by omega)
    have observed : blockObservation clearWord (clearPrefix s n) = blockObservation clearWord (clearPrefix t n) := by
      rw [clear_observed _ u.live, clear_observed _ v.live, u.cursor, v.cursor, left.pc, right.pc,
        u.regs .r12 (by decide), v.regs .r12 (by decide), left.bufferEq, right.bufferEq, buffer, u.index, v.index]
    obtain ⟨_, p', q', next⟩ := matchedFragment (finalFetch base)
      (permitS n (by omega)) (permitT n (by omega)) observed
    exact ⟨_, p.append p', q.append q', by rw [List.length_append, count, next]; rfl⟩

private theorem reset_observed {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = t.rip) :
    blockObservation [clearIndex] s = blockObservation [clearIndex] t := by
  simp [blockObservation, clearIndex, pc, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

set_option maxRecDepth 16384 in
private theorem clearResetPublic (base : Val) (back : Cpu) (startAddr : Val)
    (live : back.ms = none) (cursor : back.rip = base + 496#64 + 95#64)
    (buffer : back.regs.get .r12 = startAddr) (canonicalLoop : canonical (base + 496#64 + 97#64) = true) :
    ClearPublic base (run [clearIndex] back) startAddr := by
  have reset := resetIndex back live
  have pc : (run [clearIndex] back).rip = base + 496#64 + 97#64 :=
    reset.2.1.trans ((congrArg (· + 2#64) cursor).trans (BitVec.add_assoc _ _ _))
  have target : (run [clearIndex] back).regs.get .r12 = startAddr :=
    (congrArg (fun r : Regs => r.get .r12) reset.1).trans ((Regs.get_set_ne _ _ _ _ (by decide)).trans buffer)
  exact ⟨pc, reset.2.2.1, (congrArg (·.get .rcx) reset.1).trans (Regs.get_set_same _ _ _),
    target, (congrArg canonical pc).trans canonicalLoop⟩

private theorem clearLoopCanonical {base s m extent a} (caller : CallerEntry base s m extent a) :
    canonical (base + 496#64 + 97#64) = true :=
  ((codeAuthority caller final 496 (by decide +kernel)).code 97 (by decide +kernel)).1

private theorem clearReturnBuffer {base s m extent a} (caller : CallerEntry base s m extent a)
    (long : 112 ≤ tailLength m) :
    let chosen := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
    (extraReturned chosen).regs.get .r12 = s.regs.get .rsp - 192#64 :=
  let stage := ordinarySelected caller
  let dispatch := ordinaryExtraDispatch caller long
  let result := (ordinaryExtraFinal caller long).placement.compressor.result
  (result.saved 2).trans ((dispatch.preserved .r12 (by simp)).trans stage.buffer)

private theorem clearControl {base s m extent a} (caller : CallerEntry base s m extent a)
    (long : 112 ≤ tailLength m) :
    let chosen := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
    (extraReturned chosen).rip = base + 496#64 + 95#64 ∧ (extraReturned chosen).ms = none ∧
      ClearPublic base (clearStart chosen) (s.regs.get .rsp - 192#64) :=
  let chosen := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
  let dispatch := ordinaryExtraDispatch caller long
  let result := (ordinaryExtraFinal caller long).placement.compressor.result
  let ret := result.cursor.trans dispatch.ret
  ⟨ret, result.live, clearResetPublic base (extraReturned chosen) (s.regs.get .rsp - 192#64)
    result.live ret (clearReturnBuffer caller long) (clearLoopCanonical caller)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3200000 in
theorem ordinaryExtraMatched {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (ls : 112 ≤ tailLength m) (lt : 112 ≤ tailLength n) :
    let us := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
    let ut := selected (arbitraryFinalEntry t (ordinaryLength n)) (ordinaryLength n)
    ∃ events, LinkedReplay base (logicalAuthority base s m extentS) us events (cleared us) ∧
      LinkedReplay base (logicalAuthority base t n extentT) ut events (cleared ut) ∧ events.length ≤ 10157 := by
  let us := selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
  let ut := selected (arbitraryFinalEntry t (ordinaryLength n)) (ordinaryLength n)
  have stageS := ordinarySelected left
  have stageT := ordinarySelected right
  have extraS := ordinaryExtraFinal left ls
  have extraT := ordinaryExtraFinal right lt
  have pcS : us.rip = base + 496#64 + 73#64 := stageS.cursor.trans
    (congrArg (fun p => base + 496#64 + p) (if_neg (Nat.not_lt.mpr ls)))
  have pcT : ut.rip = base + 496#64 + 73#64 := stageT.cursor.trans
    (congrArg (fun p => base + 496#64 + p) (if_neg (Nat.not_lt.mpr lt)))
  have sp := stageS.stack.trans ((congrArg (fun p : Val => p - 328#64) stack).trans stageT.stack.symm)
  obtain ⟨_, digestS, digestT, nDigest⟩ := ordinaryDigestCallMatched left right stack stageS.live stageT.live
    (pcS.trans pcT.symm) sp (ordinaryExtraDispatch left ls) (ordinaryExtraDispatch right lt)
    extraS.placement.compressor extraT.placement.compressor
  obtain ⟨retS, liveS, clearS⟩ := clearControl left ls
  obtain ⟨retT, liveT, clearT⟩ := clearControl right lt
  obtain ⟨_, resetS, resetT, nReset⟩ := matchedFragment (finalFetch base) extraS.placement.reset
    extraT.placement.reset (reset_observed liveS liveT (retS.trans retT.symm))
  obtain ⟨_, copyS, copyT, nCopy⟩ := clearCyclesMatched clearS clearT
    (congrArg (fun p : Val => p - 192#64) stack) 14 (by decide) extraS.placement.clear extraT.placement.clear
  refine ⟨_, (digestS.append resetS).append copyS, (digestT.append resetT).append copyT, ?_⟩
  simp only [List.length_append, nReset, nCopy, List.length_cons, List.length_nil]
  omega

end Crypto.SHA512Blocks.X86_64.Caller
