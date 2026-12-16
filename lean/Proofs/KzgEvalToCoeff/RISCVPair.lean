import Proofs.KzgEvalToCoeff.RISCVCorrectness
import Proofs.KzgDomain.Qualified.RISCVRootPublic

set_option autoImplicit false

namespace Crypto.Kzg.EvalToCoeff.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches entered_frame_observations frame frame_effect)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_pc)

open Crypto.RISCV64.SailPort (Machine ScalarBoard)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

variable {base : Addr} {s start mid entry swapped u : CPU} {c : Invocation base s} {env : Environment base s}
  {before roots prep rev setup : List (List Access)} {m mRoot mCall mBit mFft : Machine}
  (first : FirstCall c env before m start) (root : RootsRun c env before m start roots mRoot mid)
  (second : SecondCall (mid := mid) c env (before.length + roots.length) mRoot prep mCall entry)
  (bit : ReversalRun first root second rev mBit swapped)
  (third : ThirdCall (mid := swapped) c env (before.length + roots.length + prep.length + rev.length) mBit setup mFft u)

theorem ThirdCall.launch (im : FftImage base s) (first : FirstCall c env before m start)
    (root : RootsRun c env before m start roots mRoot mid)
    (second : SecondCall (mid := mid) c env (before.length + roots.length) mRoot prep mCall entry)
    (bit : ReversalRun first root second rev mBit swapped)
    (third : ThirdCall (mid := swapped) c env
      (before.length + roots.length + prep.length + rev.length) mBit setup mFft u) :
    Launch c env u (before.length + roots.length + prep.length + rev.length + setup.length) mFft :=
  ⟨third.handoff first root second bit,im,
    env.board.of_system (first.stable.trans (root.stable.trans
      (second.system.trans (bit.system.trans third.system)))),third.alive⟩

include first root second bit third in
theorem ThirdCall.saves (p : Addr) (hit : (saves s).Contains p) : u.mem.cells p = swapped.mem.cells p := by
  have eq := third.agree.memory p (.inr (.inl (c.saves_inside p hit)))
  rw [(fft_entry_edge (bit.arguments first root second).1).2.2] at eq
  exact eq.symm

theorem executable {base : Addr} (c : Call base) (env : Environment base c.cpu) :
    ∃ trace out, Scheduled c env trace out ∧ trace.length ≤ stepBound := by
  obtain ⟨before, mStart, start, first⟩ := c.ready.first_call env
  obtain ⟨roots, mRoot, mid, root, bound⟩ := first.run_roots
  obtain ⟨prep, mCall, entry, second⟩ := first.second_call root
  obtain ⟨reverse, mBit, swapped, bit⟩ := second.run_reversal first root
  obtain ⟨setup,mFft,u,third⟩ := bit.third_call first root second
  have a := third.launch c.image first root second bit
  obtain ⟨_,_,inner,run,_,limit⟩ := a.pair a rfl rfl
  obtain ⟨mAfter,steps,_,alive,stable⟩ := run.path
  obtain ⟨finish,mFinish,out,last⟩ := run.finish a alive (a.board.of_system stable)
    (third.saves first root second bit) (bit.saved_word first root second) (bit.save_readable first root second)
  have firstSteps := (congrArg List.length first.nativeTrace).trans (observations_length _ _)
  have prepSteps := (congrArg List.length second.nativeTrace).trans (observations_length _ _)
  have setupSteps := (congrArg List.length third.nativeTrace).trans (observations_length _ _)
  have finalSteps := (congrArg List.length last.tracePublic).trans (epilogue_count _ _)
  exact ⟨_,out,.phases first root second bit third a run steps stable last,
    total_bound firstSteps bound prepSteps bit.bound setupSteps limit finalSteps⟩

private theorem third_observations {a b : CPU} (pc : a.pc = b.pc) :
    observations fftFragment a = observations fftFragment b := by
  have shape (u : CPU) : observations fftFragment u =
      [0,2,6,10,12,16,20].map (fun (n : Nat) =>
        [Access.fetch (u.pc + BitVec.ofNat 64 n) (if n = 0 ∨ n = 10 then 2 else 4)]) := by
    change [[Access.fetch (u.pc) 2],
      [Access.fetch (u.pc + 2#64) 4],
      [Access.fetch (u.pc + 2#64 + 4#64) 4],
      [Access.fetch (u.pc + 2#64 + 4#64 + 4#64) 2],
      [Access.fetch (u.pc + 2#64 + 4#64 + 4#64 + 2#64) 4],
      [Access.fetch (u.pc + 2#64 + 4#64 + 4#64 + 2#64 + 4#64) 4],
      [Access.fetch (u.pc + 2#64 + 4#64 + 4#64 + 2#64 + 4#64 + 4#64) 4]] = _
    simp only [List.map_cons,List.map_nil,BitVec.add_assoc]
    simp
  rw [shape,shape,pc]

private theorem first_observations {a b : CPU} (pc : a.pc = b.pc) (stack : a.reg 2#5 = b.reg 2#5) :
    observations rootFragment a = observations rootFragment b := by
  rw [first_trace, first_trace, pc, stack]

private theorem second_observations {a b : CPU} (pc : a.pc = b.pc) :
    observations reversalFragment a = observations reversalFragment b := by
  have shape (u : CPU) : observations reversalFragment u =
      [0, 2, 6, 10, 14, 18].map (fun (n : Nat) => [Access.fetch (u.pc + BitVec.ofNat 64 n) (if n = 0 then 2 else 4)]) := by
    change [[Access.fetch u.pc 2], [Access.fetch (u.pc + 2#64) 4],
      [Access.fetch (u.pc + 2#64 + 4#64) 4], [Access.fetch (u.pc + 2#64 + 4#64 + 4#64) 4],
      [Access.fetch (u.pc + 2#64 + 4#64 + 4#64 + 4#64) 4],
      [Access.fetch (u.pc + 2#64 + 4#64 + 4#64 + 4#64 + 4#64) 4]] = _
    simp only [BitVec.add_assoc, List.map_cons, List.map_nil, BitVec.add_zero]
    rfl
  rw [shape, shape, pc]

attribute [local irreducible] Crypto.KzgBitReversal.RISCV64.invocationCode

set_option maxHeartbeats 4000000 in
theorem paired_scheduled {base : Addr} {a b : Call base} (leftEnv : Environment base a.cpu)
    (rightEnv : Environment base b.cpu) (shared : PublicCall a b) :
    ∃ trace left right, Scheduled a leftEnv trace left ∧ Scheduled b rightEnv trace right := by
  obtain ⟨beforeA, mA, startA, firstA⟩ := a.ready.first_call leftEnv
  obtain ⟨beforeB, mB, startB, firstB⟩ := b.ready.first_call rightEnv
  have eq := firstA.nativeTrace.trans
    ((first_observations (a.ready.pc.trans b.ready.pc.symm) shared.stack).trans firstB.nativeTrace.symm)
  subst beforeB
  have rootStack : (rootView base a.cpu).reg 2#5 = (rootView base b.cpu).reg 2#5 := by
    change (rootEntry base a.cpu).reg 2#5 = (rootEntry base b.cpu).reg 2#5
    rw [root_entry_stack, root_entry_stack, shared.stack]
  have rootDest : (rootView base a.cpu).reg 11#5 = (rootView base b.cpu).reg 11#5 := by
    change (rootEntry base a.cpu).reg 11#5 = (rootEntry base b.cpu).reg 11#5
    rw [root_entry_destination, root_entry_destination, shared.roots]
  have rootInput : (rootView base a.cpu).reg 10#5 = (rootView base b.cpu).reg 10#5 := by
    change (rootEntry base a.cpu).reg 10#5 = (rootEntry base b.cpu).reg 10#5
    rw [root_entry_order, root_entry_order]
  obtain ⟨_, _, roots, pathA, pathB, resultA, resultB⟩ :=
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.paired_with_results a.ready.native_roots.borrowed b.ready.native_roots.borrowed rootStack rootInput rootDest
  obtain ⟨mRootA, midA, rootA⟩ := firstA.schedule_roots resultA pathA
  obtain ⟨mRootB, midB, rootB⟩ := firstB.schedule_roots resultB pathB
  obtain ⟨prepA, mCallA, entryA, secondA⟩ := firstA.second_call rootA
  obtain ⟨prepB, mCallB, entryB, secondB⟩ := firstB.second_call rootB
  have eq := secondA.nativeTrace.trans
    ((second_observations (rootA.middle_arguments.1.trans rootB.middle_arguments.1.symm)).trans secondB.nativeTrace.symm)
  subst prepB
  obtain ⟨revA, mBitA, swappedA, bitA⟩ := secondA.run_reversal firstA rootA
  obtain ⟨revB, mBitB, swappedB, bitB⟩ := secondB.run_reversal firstB rootB
  have sameBit : Crypto.Poly1305.RISCV64.PublicFlow Crypto.KzgBitReversal.RISCV64.entryPublic
      (Crypto.KzgBitReversal.RISCV64.entered entryA) (Crypto.KzgBitReversal.RISCV64.entered entryB) := by
    let left := secondA.native_reversal firstA rootA
    let right := secondB.native_reversal firstB rootB
    obtain ⟨_, pcA, regA, nA, dA⟩ := Crypto.KzgBitReversal.RISCV64.entered_state entryA
    obtain ⟨_, pcB, regB, nB, dB⟩ := Crypto.KzgBitReversal.RISCV64.entered_state entryB
    refine ⟨?_, ?_⟩
    · rw [pcA, pcB, show entryA.pc = reversalBase base from left.pc, show entryB.pc = reversalBase base from right.pc]
    intro r member
    simp only [Crypto.KzgBitReversal.RISCV64.entryPublic, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [regA _ (by decide) (by decide), regB _ (by decide) (by decide)]
      exact (secondA.register_eq _).trans ((reversal_entry_edge rootA.middle_arguments.1).2.1.trans
        ((reversal_entry_edge rootB.middle_arguments.1).2.1.symm.trans (secondB.register_eq _).symm))
    · rw [regA _ (by decide) (by decide), regB _ (by decide) (by decide)]
      exact (secondA.reverse_dest rootA).trans (shared.destination.trans (secondB.reverse_dest rootB).symm)
    · rw [nA, nB]
      exact left.lengthArg.trans right.lengthArg.symm
    · rw [dA, dB]
      exact left.sizeArg.trans right.sizeArg.symm
  have sameReverse : revA = revB := by
    open Crypto.KzgBitReversal.RISCV64 Crypto.Poly1305.RISCV64 in
    rw [bitA.nativeTrace, bitB.nativeTrace, callCode, Crypto.Poly1305.RISCV64.observations_append, Crypto.Poly1305.RISCV64.observations_append, enter_trace, enter_trace]
    rw [show entryA.pc = reversalBase base from (secondA.native_reversal firstA rootA).pc,
      show entryB.pc = reversalBase base from (secondB.native_reversal firstB rootB).pc,
      secondA.order_ptr rootA, secondB.order_ptr rootB,
      secondA.stride_ptr rootA, secondB.stride_ptr rootB]
    exact congrArg (_ ++ ·) (invocation_trace 12 32 sameBit)
  subst revB
  obtain ⟨setupA,mFftA,uA,thirdA⟩ := bitA.third_call firstA rootA secondA
  obtain ⟨setupB,mFftB,uB,thirdB⟩ := bitB.third_call firstB rootB secondB
  have same := thirdA.nativeTrace.trans
    ((third_observations ((bitA.arguments firstA rootA secondA).1.trans
      (bitB.arguments firstB rootB secondB).1.symm)).trans thirdB.nativeTrace.symm)
  subst setupB
  have lA := thirdA.launch a.image firstA rootA secondA bitA
  have lB := thirdB.launch b.image firstB rootB secondB bitB
  obtain ⟨_,_,inner,runA,runB,_⟩ := lA.pair lB
    (by simp only [fftFrame,shared.stack]) (by simp only [args,shared.destination,shared.roots])
  obtain ⟨mAfterA,stepsA,_,aliveA,stableA⟩ := runA.path
  obtain ⟨finishA,mFinishA,outA,lastA⟩ := runA.finish lA aliveA (lA.board.of_system stableA)
    (thirdA.saves firstA rootA secondA bitA) (bitA.saved_word firstA rootA secondA)
    (bitA.save_readable firstA rootA secondA)
  obtain ⟨mAfterB,stepsB,_,aliveB,stableB⟩ := runB.path
  obtain ⟨finishB,mFinishB,outB,lastB⟩ := runB.finish lB aliveB (lB.board.of_system stableB)
    (thirdB.saves firstB rootB secondB bitB) (bitB.saved_word firstB rootB secondB)
    (bitB.save_readable firstB rootB secondB)
  have sameFinish : finishA = finishB := by rw [lastA.tracePublic,lastB.tracePublic,shared.stack]
  subst finishB
  exact ⟨_,outA,outB,.phases firstA rootA secondA bitA thirdA lA runA stepsA stableA lastA,
    .phases firstB rootB secondB bitB thirdB lB runB stepsB stableB lastB⟩

end Crypto.Kzg.EvalToCoeff.RISCV64
