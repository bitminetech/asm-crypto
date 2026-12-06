import Proofs.Ed25519PublicKey.X86PointCoreTrace
import Proofs.Ed25519PublicKey.X86PointMulReference

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (fetch_loaded)

def maskLoadEvents (pc src : Val) : List Event :=
  [(pc, maskMoveIndex, []), (pc + 3#64, maskShiftIndex, []),
    (pc + 7#64, maskReadByte, [⟨false, src, 1⟩]),
    (pc + 12#64, maskCountMove, []), (pc + 15#64, maskCountRestrict, [])]

private theorem countMovePC (s : Cpu) (live : s.ms = none) : (step maskCountMove s).rip = s.rip + 3#64 := by
  simp [maskCountMove, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, wellFormed2, Operand.isMem]

private theorem maskByte_observes (s : Cpu) :
    localAccesses s maskReadByte = some [⟨false, s.regs.get .rbp + s.regs.get .rax, 1⟩] := by
  simp [maskReadByte, maskByteEA, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.operandAccess, Crypto.X86_64.dataAccesses,
    Ea.addr, Ea.offset, Scale.toVal]

theorem maskLoad_observed (s : Cpu) (live : s.ms = none) :
    observeScalarCode mulMaskLoad s = maskLoadEvents s.rip (scalarAddress s) := by
  have copied : (step maskMoveIndex s).rip = s.rip + 3#64 := congrArg (fun v => v.2.1) (moveIndex_effect s live)
  have forIndex := maskedIndex_effect s live
  have atByte : (maskedIndex s).rip = s.rip + 7#64 := congrArg (fun v => v.2.1) forIndex
  have forByte := maskReadByte_effect (maskedIndex s) (congrArg (fun v => v.2.2.2) forIndex)
  have atCount : (maskedByte s).rip = s.rip + 12#64 := by
    rw [show (maskedByte s).rip = _ from congrArg (fun v => v.2.1) forByte, atByte, BitVec.add_assoc]
    rfl
  have afterCount : (copiedMaskCount s).rip = s.rip + 15#64 := by
    rw [show (copiedMaskCount s).rip = _ from countMovePC (maskedByte s) (congrArg (fun v => v.2.2.2) forByte),
      atCount, BitVec.add_assoc]
    rfl
  have address : (maskedIndex s).regs.get .rbp + (maskedIndex s).regs.get .rax = scalarAddress s := by
    rw [show (maskedIndex s).regs = _ from congrArg Prod.fst forIndex, Regs.get_set_same,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbp)]
    rfl
  change [(s.rip, maskMoveIndex, []), ((step maskMoveIndex s).rip, maskShiftIndex, []),
    ((maskedIndex s).rip, maskReadByte, (localAccesses (maskedIndex s) maskReadByte).getD []),
    ((maskedByte s).rip, maskCountMove, []), ((copiedMaskCount s).rip, maskCountRestrict, [])] = _
  rw [copied, atByte, atCount, afterCount, maskByte_observes, address]
  rfl

private theorem controlObserved {windows base authority s i}
    (a : PointControlAccess pointMulImage (imageBase windows base .pointMul) authority s i) :
    LinkedReplay windows base authority s [(s.rip, i, [])] (step i s) := by
  obtain ⟨_, fits, site, instr⟩ := a.site
  exact .step .pointMul (fetch_loaded a.code site fits instr) (.control a.live a.form) a.grant (.nil _)

def maskEvents (pc addr : Val) : List Event :=
  maskLoadEvents pc addr ++ [(pc + 18#64, mulScalarShift, []), (pc + 20#64, mulMaskAnd, []),
    (pc + 23#64, mulNegMask, []), (pc + 26#64, mulClearIndex, [])]

set_option maxRecDepth 8192 in
theorem mask_replaysPublic {windows base authority s}
    (a : MulMaskAccess (imageBase windows base .pointMul) authority s) (live : s.ms = none) :
    LinkedReplay windows base authority s (maskEvents s.rip (scalarAddress s)) (mulMasked s) := by
  have first := LinkedReplay.fromScalar (routine := .pointMul) (fun _ => rfl) (scalarAccessTrace a.load)
  rw [maskLoad_observed s live] at first
  have scalar := controlObserved a.shift
  have bit := LinkedReplay.fromScalar (routine := .pointMul) (fun _ => rfl) (scalarAccessTrace a.bit)
  have neg := controlObserved a.negate
  have clear := LinkedReplay.fromScalar (routine := .pointMul) (fun _ => rfl) (scalarAccessTrace a.clear)
  have load := mulMaskLoaded_effect s live
  have pcs := maskSuffix_pcs s live
  have ob (u : Cpu) : observeScalarCode [mulMaskAnd] u = [(u.rip, mulMaskAnd, [])] := rfl
  have oc (u : Cpu) : observeScalarCode [mulClearIndex] u = [(u.rip, mulClearIndex, [])] := rfl
  rw [load.pc] at scalar
  rw [ob, pcs.1] at bit
  rw [pcs.2.1] at neg
  rw [oc, pcs.2.2] at clear
  have rest := ((scalar.append bit).append neg).append clear
  exact first.append rest

private theorem selectorEvents_count (pc sp : Val) (n : Nat) (bound : n ≤ 16) :
    (selectorEvents pc sp n bound).length = n * 9 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [selectorEvents, List.length_append, ih (by omega)]
    have next : (selectEvents pc sp ⟨n, by omega⟩).length = 9 := rfl
    rw [next]
    omega

set_option maxRecDepth 8192 in
theorem selectAndLatch_linkedTracePublic_count {windows base authS authT s t} (i : Fin 256)
    (maskS : MulMaskAccess (imageBase windows base .pointMul) authS s)
    (maskT : MulMaskAccess (imageBase windows base .pointMul) authT t)
    (bodyS : ∀ n : Fin 16, PointMulAccess (imageBase windows base .pointMul) authS (selectPrefix (mulMasked s) n.val) mulSelectWord)
    (bodyT : ∀ n : Fin 16, PointMulAccess (imageBase windows base .pointMul) authT (selectPrefix (mulMasked t) n.val) mulSelectWord)
    (latchS : PointMulAccess (imageBase windows base .pointMul) authS (selectPrefix (mulMasked s) 16) mulLatchCode)
    (latchT : PointMulAccess (imageBase windows base .pointMul) authT (selectPrefix (mulMasked t) 16) mulLatchCode)
    (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (scalar : s.regs.get .rbp = t.regs.get .rbp)
    (countS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (countT : t.regs.get .r12 = BitVec.ofNat 64 i.val)
    (canonS : canonical (mulMasked s).rip = true) (canonT : canonical (mulMasked t).rip = true) :
    ∃ es, LinkedReplay windows base authS s es (run mulLatchCode (selectPrefix (mulMasked s) 16)) ∧
      LinkedReplay windows base authT t es (run mulLatchCode (selectPrefix (mulMasked t) 16)) ∧ es.length ≤ 160 := by
  have nativeS := mask_replaysPublic maskS liveS
  have nativeT := mask_replaysPublic maskT liveT
  have address : scalarAddress s = scalarAddress t := by rw [scalarAddress, scalarAddress, scalar, countS, countT]
  have maskObs := congrArg₂ maskEvents pc address
  have a := mulMasked_effect s liveS
  have b := mulMasked_effect t liveT
  have prepS : SelectLoopPlacement (mulMasked s) (scalarSelected s) := ⟨a.live, canonS, a.cursor, a.mask⟩
  have prepT : SelectLoopPlacement (mulMasked t) (scalarSelected t) := ⟨b.live, canonT, b.cursor, b.mask⟩
  have signedPC := a.pc.trans ((congrArg (· + 28#64) pc).trans b.pc.symm)
  have signedSP := a.stack.trans (sp.trans b.stack.symm)
  have selectObs :
      selectorEvents (mulMasked s).rip ((mulMasked s).regs.get .rsp) 16 (by decide) =
        selectorEvents (mulMasked t).rip ((mulMasked t).regs.get .rsp) 16 (by decide) := by
    change selectorEvents _ ((mulMasked s).regs.get .rsp) 16 _ = selectorEvents _ ((mulMasked t).regs.get .rsp) 16 _
    rw [signedPC, signedSP]
  have selectS := selectLoop_replaysPublic prepS bodyS
  have selectT := selectLoop_replaysPublic prepT bodyT
  have aEnd := selectPrefix_effect (mulMasked s) (scalarSelected s) prepS 16 (by decide)
  have bEnd := selectPrefix_effect (mulMasked t) (scalarSelected t) prepT 16 (by decide)
  have backS := mulLatch_replaysPublic aEnd.live latchS
  have backT := mulLatch_replaysPublic bEnd.live latchT
  have latchPC := aEnd.pc.trans ((congrArg (fun p => p + (if (16 : Nat) < 16 then 0#64 else 38#64)) signedPC).trans bEnd.pc.symm)
  rw [latchPC] at backS
  refine ⟨_, (nativeS.append selectS).append backS,
    ((maskObs.symm ▸ nativeT).append (selectObs.symm ▸ selectT)).append backT, ?_⟩
  simp only [List.length_append, selectorEvents_count, maskEvents, maskLoadEvents, List.length_cons, List.length_nil]
  decide

set_option maxRecDepth 8192 in
theorem selectAndLatch_linkedTracePublic {windows base authS authT s t} (i : Fin 256)
    (maskS : MulMaskAccess (imageBase windows base .pointMul) authS s)
    (maskT : MulMaskAccess (imageBase windows base .pointMul) authT t)
    (bodyS : ∀ n : Fin 16, PointMulAccess (imageBase windows base .pointMul) authS (selectPrefix (mulMasked s) n.val) mulSelectWord)
    (bodyT : ∀ n : Fin 16, PointMulAccess (imageBase windows base .pointMul) authT (selectPrefix (mulMasked t) n.val) mulSelectWord)
    (latchS : PointMulAccess (imageBase windows base .pointMul) authS (selectPrefix (mulMasked s) 16) mulLatchCode)
    (latchT : PointMulAccess (imageBase windows base .pointMul) authT (selectPrefix (mulMasked t) 16) mulLatchCode)
    (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (scalar : s.regs.get .rbp = t.regs.get .rbp)
    (countS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (countT : t.regs.get .r12 = BitVec.ofNat 64 i.val)
    (canonS : canonical (mulMasked s).rip = true) (canonT : canonical (mulMasked t).rip = true) :
    ∃ es, LinkedReplay windows base authS s es (run mulLatchCode (selectPrefix (mulMasked s) 16)) ∧
      LinkedReplay windows base authT t es (run mulLatchCode (selectPrefix (mulMasked t) 16)) := by
  obtain ⟨es, ps, pt, _⟩ := selectAndLatch_linkedTracePublic_count i maskS maskT bodyS bodyT latchS latchT
    liveS liveT pc sp scalar countS countT canonS canonT
  exact ⟨es, ps, pt⟩

end Crypto.Ed25519.PublicKey.X86_64
