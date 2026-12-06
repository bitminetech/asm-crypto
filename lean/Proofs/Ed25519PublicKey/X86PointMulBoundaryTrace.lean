import Proofs.Ed25519PublicKey.X86PointMulEntryTrace
import Proofs.Ed25519PublicKey.X86CopyResult

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

private theorem copyObserveAppend (a b : List Instr) (s : Cpu) :
    observeScalarCode (a ++ b) s = observeScalarCode a s ++ observeScalarCode b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, observeScalarCode, ih, run, List.foldl_cons]

private theorem copyRead_observed (s : Cpu) (off : Nat) :
    localAccesses s (stackCopyRead off) = some [⟨false, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩] := by
  simp [stackCopyRead, localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

private theorem copyWrite_observed (s : Cpu) (off : Nat) :
    localAccesses s (stackCopyWrite off) = some [⟨true, s.regs.get .rbx + BitVec.ofNat 64 off, 8⟩] := by
  simp [stackCopyWrite, localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

private theorem copyWordTrace (s : Cpu) (start i : Nat) (live : s.ms = none) :
    observeScalarCode (stackCopyWord start i) s =
      [(s.rip, stackCopyRead (start + 8 * i), [⟨false, s.regs.get .rsp + BitVec.ofNat 64 (start + 8 * i), 8⟩]),
        (s.rip + BitVec.ofNat 64 (stackCopyRead (start + 8 * i)).len,
          stackCopyWrite (8 * i), [⟨true, s.regs.get .rbx + BitVec.ofNat 64 (8 * i), 8⟩])] := by
  let load := stackCopyRead (start + 8 * i)
  have read := stackCopyRead_effect s (start + 8 * i) live
  have dest : (step load s).regs.get .rbx = s.regs.get .rbx := by
    rw [show step load s = _ from read]
    simp [Regs.get_set_ne]
  change [(s.rip, load, (localAccesses s load).getD []),
    ((step load s).rip, stackCopyWrite (8 * i), (localAccesses (step load s) (stackCopyWrite (8 * i))).getD [])] = _
  rw [copyRead_observed, copyWrite_observed, dest, show (step load s).rip = _ from congrArg Cpu.rip read]
  rfl

private theorem copyWordClock (s : Cpu) (start i : Nat) (live : s.ms = none) :
    (run (stackCopyWord start i) s).rip = s.rip + BitVec.ofNat 64 (stackCopyRead (start + 8 * i)).len +
      BitVec.ofNat 64 (stackCopyWrite (8 * i)).len := by
  let mid := step (stackCopyRead (start + 8 * i)) s
  have read := stackCopyRead_effect s (start + 8 * i) live
  have running : mid.ms = none := (congrArg Cpu.ms read).trans live
  have write := stackCopyWrite_effect mid (8 * i) running
  change (step (stackCopyWrite (8 * i)) mid).rip = _
  exact (congrArg Cpu.rip write).trans (congrArg (· + _) (congrArg Cpu.rip read))

private theorem stackCopyTrace {s t : Cpu} (start count : Nat)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (dst : s.regs.get .rbx = t.regs.get .rbx)
    (ls : s.ms = none) (lt : t.ms = none) :
    observeScalarCode ((List.range count).flatMap (stackCopyWord start)) s =
      observeScalarCode ((List.range count).flatMap (stackCopyWord start)) t ∧
      (stackCopyPrefix s start count).rip = (stackCopyPrefix t start count).rip ∧
      (stackCopyPrefix s start count).regs.get .rsp = s.regs.get .rsp ∧
      (stackCopyPrefix t start count).regs.get .rsp = t.regs.get .rsp ∧
      (stackCopyPrefix s start count).regs.get .rbx = s.regs.get .rbx ∧
      (stackCopyPrefix t start count).regs.get .rbx = t.regs.get .rbx ∧
      (stackCopyPrefix s start count).ms = none ∧ (stackCopyPrefix t start count).ms = none := by
  induction count with
  | zero => exact ⟨rfl, pc, rfl, rfl, rfl, rfl, ls, lt⟩
  | succ n ih =>
    obtain ⟨front, atPC, spS, spT, outS, outT, liveS, liveT⟩ := ih
    let a := stackCopyPrefix s start n
    let b := stackCopyPrefix t start n
    have stepA := stackCopyWord_effect a start n liveS
    have stepB := stackCopyWord_effect b start n liveT
    have samePC : a.rip = b.rip := atPC
    have sameSP : a.regs.get .rsp = b.regs.get .rsp := spS.trans (sp.trans spT.symm)
    have sameOut : a.regs.get .rbx = b.regs.get .rbx := outS.trans (dst.trans outT.symm)
    have obs : observeScalarCode (stackCopyWord start n) a = observeScalarCode (stackCopyWord start n) b := by
      rw [copyWordTrace a start n liveS, copyWordTrace b start n liveT, samePC, sameSP, sameOut]
    refine ⟨?_, ?_⟩
    · rw [List.range_succ, List.flatMap_append, copyObserveAppend, copyObserveAppend, front,
        ← stackCopyPrefix_code, ← stackCopyPrefix_code]
      exact congrArg (fun tail => observeScalarCode ((List.range n).flatMap (stackCopyWord start)) t ++ tail) obs
    · have equalPC := (copyWordClock a start n liveS).trans
        ((congrArg (fun p => p + BitVec.ofNat 64 (stackCopyRead (start + 8 * n)).len +
           BitVec.ofNat 64 (stackCopyWrite (8 * n)).len) samePC).trans (copyWordClock b start n liveT).symm)
      exact ⟨equalPC, stepA.stack.trans spS, stepB.stack.trans spT, stepA.output.trans outS, stepB.output.trans outT,
        stepA.live, stepB.live⟩

set_option maxRecDepth 8192 in
theorem pointMulFinish_linkedTracePublic_count {windows base a b s t}
    (ps : PointMulPlacement (imageBase windows base .pointMul) a s)
    (pt : PointMulPlacement (imageBase windows base .pointMul) b t)
    (pc : (mulFinished s).rip = (mulFinished t).rip)
    (sp : (mulFinished s).regs.get .rsp = (mulFinished t).regs.get .rsp)
    (dst : (mulFinished s).regs.get .rbx = (mulFinished t).regs.get .rbx)
    (ls : (mulFinished s).ms = none) (lt : (mulFinished t).ms = none) :
    ∃ es, LinkedReplay windows base a (mulFinished s) es (mulReturned s) ∧
      LinkedReplay windows base b (mulFinished t) es (mulReturned t) ∧ es.length ≤ 128 := by
  have wordCode : mulOutputCode = (List.range 16).flatMap (stackCopyWord 0) := by decide +kernel
  obtain ⟨trace, rip, stackS, stackT, _, _, liveS, liveT⟩ := stackCopyTrace 0 16 pc sp dst ls lt
  obtain ⟨_, copyS, copyT, copyCount⟩ := entryFragment_count ps.output pt.output (wordCode.symm ▸ trace)
  have shape (u : Cpu) : mulOutput u = stackCopyPrefix (mulFinished u) 0 16 := pointCopy_code (mulFinished u)
  have restorePC : (mulOutput s).rip = (mulOutput t).rip := by rw [shape s, shape t]; exact rip
  have restoreSP : (mulOutput s).regs.get .rsp = (mulOutput t).regs.get .rsp := by
    rw [shape s, shape t]
    exact stackS.trans (sp.trans stackT.symm)
  obtain ⟨_, outS, outT, outCount⟩ := entryFragment_count ps.restore pt.restore
    (callerReturn_tracePublic 392 7 restorePC restoreSP ((shape s).symm ▸ liveS) ((shape t).symm ▸ liveT))
  exact ⟨_, copyS.append outS, copyT.append outT,
    by simp only [List.length_append, copyCount, outCount]; decide +kernel⟩

set_option maxRecDepth 8192 in
theorem pointMulFinish_linkedTracePublic {windows base a b s t}
    (ps : PointMulPlacement (imageBase windows base .pointMul) a s)
    (pt : PointMulPlacement (imageBase windows base .pointMul) b t)
    (pc : (mulFinished s).rip = (mulFinished t).rip)
    (sp : (mulFinished s).regs.get .rsp = (mulFinished t).regs.get .rsp)
    (dst : (mulFinished s).regs.get .rbx = (mulFinished t).regs.get .rbx)
    (ls : (mulFinished s).ms = none) (lt : (mulFinished t).ms = none) :
    ∃ es, LinkedReplay windows base a (mulFinished s) es (mulReturned s) ∧
      LinkedReplay windows base b (mulFinished t) es (mulReturned t) := by
  obtain ⟨es, ps', pt', _⟩ := pointMulFinish_linkedTracePublic_count ps pt pc sp dst ls lt
  exact ⟨es, ps', pt'⟩

end Crypto.Ed25519.PublicKey.X86_64
