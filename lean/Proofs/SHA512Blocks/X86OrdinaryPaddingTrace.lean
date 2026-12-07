import Proofs.SHA512Blocks.X86OrdinaryFinalizeTrace

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 hiding zeroPrefix_effect
open Crypto.SHA512OneShot.X86_64 (zeroPrefix_effect ZeroInput)
open Crypto.SHA512CallerRebindImage.X86_64 (final)

set_option maxRecDepth 8192 in
theorem zeroPrefix_matched {base a b s t first}
    (ps : ZeroPlacement base a s first) (pt : ZeroPlacement base b t first)
    (is : ZeroInput s first) (it : ZeroInput t first) (pc : s.rip = t.rip)
    (buffer : s.regs.get .r12 = t.regs.get .r12) (n : Nat) (bound : first + n ≤ 128) :
    ∃ code es, MachineSeedReplay seedDecode final base a s code es (zeroPrefix s n) ∧
      MachineSeedReplay seedDecode final base b t code es (zeroPrefix t n) ∧ es.length ≤ n * 16 := by
  induction n with
  | zero => exact ⟨[], [], .nil _, .nil _, Nat.le_refl 0⟩
  | succ n ih =>
    obtain ⟨_, _, prevS, prevT, priorCount⟩ := ih (by omega)
    let u := zeroPrefix s n
    let v := zeroPrefix t n
    have us := zeroPrefix_effect s first is n (by omega)
    have vt := zeroPrefix_effect t first it n (by omega)
    have line := us.pc.trans (pc.trans vt.pc.symm)
    obtain ⟨testEvents, testS, testT⟩ := seedReplay_matched
      (ps.test n (by omega)) (pt.test n (by omega)) (zeroTest_observedMatch us.live vt.live line)
    have afterS := zeroTest_effect u us.live (by rw [us.pc]; exact is.tail)
    have afterT := zeroTest_effect v vt.live (by rw [vt.pc]; exact it.tail)
    have index : u.regs.get .rcx = v.regs.get .rcx := us.index.trans vt.index.symm
    have address : (zeroTested u).rip = (zeroTested v).rip := by rw [afterS.pc, afterT.pc, line, index]
    have counter : (zeroTested u).regs.get .rcx = (zeroTested v).regs.get .rcx := by
      rw [afterS.regs, afterT.regs, index]
    have ptr : (zeroTested u).regs.get .r12 = (zeroTested v).regs.get .r12 := by
      rw [afterS.regs, afterT.regs, us.buffer, vt.buffer, buffer]
    obtain ⟨writeEvents, writeS, writeT⟩ := seedReplay_matched (ps.clear n (by omega)) (pt.clear n (by omega))
      (zeroByte_observedMatch afterS.live afterT.live address ptr counter)
    refine ⟨_, _, seedReplay_append prevS (seedReplay_append testS writeS),
      seedReplay_append prevT (seedReplay_append testT writeT), ?_⟩
    have testCount : testEvents.length ≤ 8 := by rw [testS.event_count]; decide +kernel
    have writeCount : writeEvents.length ≤ 8 := by rw [writeS.event_count]; decide +kernel
    simp only [List.length_append]
    omega

theorem zeroFinished_matched {base a b s t first}
    (ps : ZeroPlacement base a s first) (pt : ZeroPlacement base b t first)
    (is : ZeroInput s first) (it : ZeroInput t first) (pc : s.rip = t.rip)
    (fit : first ≤ 128) (buffer : s.regs.get .r12 = t.regs.get .r12) :
    ∃ code es, MachineSeedReplay seedDecode final base a s code es (zeroTested (zeroPrefix s (128 - first))) ∧
      MachineSeedReplay seedDecode final base b t code es (zeroTested (zeroPrefix t (128 - first))) ∧ es.length ≤ 2064 := by
  obtain ⟨_, _, bodyS, bodyT, bodyCount⟩ := zeroPrefix_matched ps pt is it pc buffer (128 - first) (by omega)
  have ls := zeroPrefix_effect s first is (128 - first) (by omega)
  have lt := zeroPrefix_effect t first it (128 - first) (by omega)
  obtain ⟨testEvents, testS, testT⟩ := seedReplay_matched (ps.test (128 - first) (by omega)) (pt.test (128 - first) (by omega))
    (zeroTest_observedMatch ls.live lt.live (ls.pc.trans (pc.trans lt.pc.symm)))
  refine ⟨_, _, seedReplay_append bodyS testS, seedReplay_append bodyT testT, ?_⟩
  have lastCount : testEvents.length ≤ 16 := by rw [testS.event_count]; decide +kernel
  simp only [List.length_append]
  omega

set_option maxRecDepth 16384 in
theorem ordinaryZeroMatched {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (size : m.bytes.size = n.bytes.size) :
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS)
        (finalMarked (arbitraryFinalEntry s (ordinaryLength m))) events
        (padded (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)) ∧
      LinkedReplay base (logicalAuthority base t n extentT)
        (finalMarked (arbitraryFinalEntry t (ordinaryLength n))) events
        (padded (arbitraryFinalEntry t (ordinaryLength n)) (ordinaryLength n)) ∧ events.length ≤ 2064 := by
  let u := finalMarked (arbitraryFinalEntry s (ordinaryLength m))
  let v := finalMarked (arbitraryFinalEntry t (ordinaryLength n))
  let first := tailLength m + 1
  have readyS := ordinaryZeroPadMemory left
  have readyT := ordinaryZeroPadMemory right
  have markedS := ordinaryFinalMarked left
  have markedT := ordinaryFinalMarked right
  have index : first = tailLength n + 1 := congrArg (fun k : Nat => k % 128 + 1) size
  have bufferS : u.regs.get .r12 = s.regs.get .rsp - 264#64 + 72#64 :=
    markedS.view.buffer.trans (congrArg (· + 72#64) (markedS.view.context.symm.trans markedS.context))
  have bufferT : v.regs.get .r12 = t.regs.get .rsp - 264#64 + 72#64 :=
    markedT.view.buffer.trans (congrArg (· + 72#64) (markedT.view.context.symm.trans markedT.context))
  have sameBuffer := bufferS.trans ((congrArg (fun p : Val => p - 264#64 + 72#64) stack).trans bufferT.symm)
  have fit : first ≤ 128 := by
    have rem : tailLength m < 128 := Nat.mod_lt _ (by decide)
    dsimp [first]
    omega
  have placementT : ZeroPlacement (base + 496#64) (logicalAuthority base t n extentT) v first :=
    index.symm ▸ zeroPlacement_fromMemory readyT
  have inputT : ZeroInput v first := index.symm ▸ readyT.input
  obtain ⟨_, events, runS, runT, bound⟩ := zeroFinished_matched (zeroPlacement_fromMemory readyS) placementT
    readyS.input inputT (readyS.pc.trans readyT.pc.symm) fit sameBuffer
  have stopS : zeroTested (zeroPrefix u (128 - first)) =
      padded (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m) := by
    unfold padded
    rw [ordinaryPaddingCount left]
    apply congrArg (fun k => zeroTested (zeroPrefix u k))
    dsimp [first]
    omega
  have stopT : zeroTested (zeroPrefix v (128 - first)) =
      padded (arbitraryFinalEntry t (ordinaryLength n)) (ordinaryLength n) := by
    unfold padded
    rw [ordinaryPaddingCount right]
    apply congrArg (fun k => zeroTested (zeroPrefix v k))
    rw [index]
    omega
  exact ⟨events, stopS ▸ LinkedReplay.fromScalar (finalFetch base) runS,
    stopT ▸ LinkedReplay.fromScalar (finalFetch base) runT, bound⟩

private def chooseEvents (pc context : Val) : List Crypto.X86_64.Event :=
  [(pc, chooseShort[0]!, [⟨false, context + 64#64, 8⟩]), (pc + 4#64, chooseShort[1]!, []),
    (pc + 8#64, chooseShort[2]!, []), (pc + 12#64, chooseShort[3]!, [])]

private theorem choose_observed (s : Cpu) (live : s.ms = none) :
    blockObservation chooseShort s = chooseEvents s.rip (s.regs.get .rbx) := by
  simp [blockObservation, chooseShort, finalOnlyOneBlock, chooseEvents, atBase,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
    Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Ea.addr, Ea.offset, Value.writeView, Value.trunc_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

private theorem zeroKeepsContext (s : Cpu) (first : Nat) (input : ZeroInput s first)
    (n : Nat) (fit : first + n ≤ 128) : (zeroPrefix s n).regs.get .rbx = s.regs.get .rbx := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let current := zeroPrefix s n
    have view := zeroPrefix_effect s first input n (by omega)
    have more : (current.regs.get .rcx).toNat < 128 := by
      rw [show current.regs.get .rcx = _ from view.index, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : first + n < 2^64)]
      omega
    exact (zeroIteration_keepsReg current view.live more
      (by rw [show current.rip = _ from view.pc]; exact input.head)
      (by rw [show current.rip = _ from view.pc]; exact input.tail) .rbx (by decide)).trans (ih (by omega))

set_option maxRecDepth 8192 in
private theorem choosePublic {base s m extent auth} (caller : CallerEntry base s m extent auth) :
    let u := padded (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
    u.rip = base + 496#64 + 59#64 ∧ u.ms = none ∧ u.regs.get .rbx = s.regs.get .rsp - 264#64 := by
  let f := arbitraryFinalEntry s (ordinaryLength m)
  let first := tailLength m + 1
  let count := paddingCount (ordinaryLength m)
  let middle := zeroPrefix (finalMarked f) count
  let pad := padded f (ordinaryLength m)
  have marked := ordinaryFinalMarked caller
  have ready := ordinaryZeroPadMemory caller
  have rest : tailLength m < 128 := Nat.mod_lt _ (by decide)
  have padCount : count = 127 - tailLength m := ordinaryPaddingCount caller
  have complete : first + count = 128 := by dsimp only [first]; omega
  have view := zeroPrefix_effect (finalMarked f) first ready.input count complete.le
  have out := zeroTest_effect middle view.live (by rw [show middle.rip = _ from view.pc]; exact ready.input.tail)
  have stop : ¬ (middle.regs.get .rcx).toNat < 128 := by
    rw [show middle.regs.get .rcx = _ from view.index, complete]
    decide
  refine ⟨?_, out.live, (congrArg (·.get .rbx) out.regs).trans
    ((zeroKeepsContext (finalMarked f) first ready.input count complete.le).trans marked.context)⟩
  change pad.rip = _
  rw [show pad.rip = _ from out.pc, if_neg stop, show middle.rip = _ from view.pc, marked.cursor, BitVec.add_assoc]
  rfl

set_option maxRecDepth 16384 in
theorem ordinarySelectMatched {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ events,
      LinkedReplay base (logicalAuthority base s m extentS)
        (padded (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)) events
        (selected (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)) ∧
      LinkedReplay base (logicalAuthority base t n extentT)
        (padded (arbitraryFinalEntry t (ordinaryLength n)) (ordinaryLength n)) events
        (selected (arbitraryFinalEntry t (ordinaryLength n)) (ordinaryLength n)) ∧ events.length = 4 := by
  let u := padded (arbitraryFinalEntry s (ordinaryLength m)) (ordinaryLength m)
  let v := padded (arbitraryFinalEntry t (ordinaryLength n)) (ordinaryLength n)
  obtain ⟨pcS, liveS, ctxS⟩ := choosePublic left
  obtain ⟨pcT, liveT, ctxT⟩ := choosePublic right
  have ctx := ctxS.trans ((congrArg (fun p : Val => p - 264#64) stack).trans ctxT.symm)
  have obs : blockObservation chooseShort u = blockObservation chooseShort v := by
    rw [choose_observed u liveS, choose_observed v liveT, pcS, pcT, ctx]
  exact matchedFragment (finalFetch base) (ordinarySelected left).placement.choose
    (ordinarySelected right).placement.choose obs

end Crypto.SHA512Blocks.X86_64.Caller
