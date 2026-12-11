import Proofs.X25519.ARM64LinkedRounds
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment needsFlags call_observation_public)
open Crypto.X25519.Mul.Standard.ARM64 (mov)

def PairedReplay (base : BitVec 64) (s t outS outT : Arm64.State) : Prop :=
  ∃ events, LinkedReplay base s events outS ∧ LinkedReplay base t events outT

theorem PairedReplay.append {base : BitVec 64} {s t middleS middleT outS outT : Arm64.State}
    (front : PairedReplay base s t middleS middleT) (back : PairedReplay base middleS middleT outS outT) :
    PairedReplay base s t outS outT := by
  obtain ⟨_, a, b⟩ := front
  obtain ⟨_, c, d⟩ := back
  exact ⟨_, a.append c, b.append d⟩

set_option maxRecDepth 8192 in
private theorem prep_public (i : Fin 24) :
    checkPublicFragment [] (planAt i).prepare = true ∧ needsFlags (planAt i).prepare = false := by
  have all : ∀ i : Fin 24,
      checkPublicFragment [] (planAt i).prepare = true ∧ needsFlags (planAt i).prepare = false := by decide +kernel
  exact all i

def leafArgs (plan : CallPlan) : List (BitVec 5) :=
  match plan with
  | .work (.add ..) | .work (.sub ..) | .work (.mul ..) => [0, 1, 2, 30]
  | _ => [0, 1, 30]

private theorem input_agrees {plan : CallPlan} {s t x y : Arm64.State}
    (one : plan.arguments s x) (two : plan.arguments t y) (same : PublicRegisters [] s t)
    (pc : x.pc = y.pc) (sp : x.sp = y.sp) (link : x.readReg64 .lr = y.readReg64 .lr) :
    PublicRegisters (leafArgs plan) x y := by
  refine ⟨pc, sp, ?_⟩
  cases plan <;> (try cases ‹Work›)
  all_goals
    simp only [leafArgs, List.mem_cons, List.not_mem_nil, or_false]
    intro reg inside
    rcases one with ⟨a, b⟩
    rcases two with ⟨c, d⟩
    first
    | rcases inside with rfl | rfl | rfl | rfl
      · exact a.1.trans ((congrArg (· + _) same.stack).trans c.1.symm)
      · exact a.2.trans ((congrArg (· + _) same.stack).trans c.2.symm)
      · exact b.trans ((congrArg (· + _) same.stack).trans d.symm)
      · exact link
    | rcases inside with rfl | rfl | rfl
      · first | exact a.1.trans ((congrArg (· + _) same.stack).trans c.1.symm)
              | exact a.trans ((congrArg (· + _) same.stack).trans c.symm)
      · first | exact a.2.trans ((congrArg (· + _) same.stack).trans c.2.symm)
              | exact b.trans ((congrArg (· + _) same.stack).trans d.symm)
      · exact link

theorem paired_prepare {base : BitVec 64} {i : Fin 24} {s t a b : Arm64.State}
    {left right : List InstructionObservation}
    (x : Replay (image base) s (planAt i).prepare left a)
    (y : Replay (image base) t (planAt i).prepare right b) (same : PublicRegisters [] s t) :
    left = right ∧ PublicRegisters [] a b ∧
      PublicRegisters (leafArgs (planAt i)) (callee i a) (callee i b) := by
  have noFlags : needsFlags (planAt i).prepare = true → s.pstate = t.pstate := by
    rw [(prep_public i).2]
    simp
  have timing := replay_public x y same noFlags (prep_public i).1
  have stateX := replay_state x
  have stateY := replay_state y
  subst a b
  obtain ⟨_, ax, ay, az, spA, _, _⟩ := callee_registers i (runDecoded (planAt i).prepare s)
  obtain ⟨_, bx, by₁, bz, spB, _, _⟩ := callee_registers i (runDecoded (planAt i).prepare t)
  have input : ∀ v : Arm64.State, (planAt i).arguments v (callee i (runDecoded (planAt i).prepare v)) := by
    intro v
    have lower := ((planAt i).prepare_effect v).1
    obtain ⟨_, x, y, z, _, _, _⟩ := callee_registers i (runDecoded (planAt i).prepare v)
    generalize planAt i = plan at lower ⊢
    cases plan <;> (try cases ‹Work›) <;> simp only [CallPlan.arguments] at lower ⊢ <;>
      simpa only [x, y, z] using lower
  have event := call_observation_public (CallPlan.displacement (siteAt i) (planAt i))
    timing.2.pc timing.2.stack
  have callPC : (callee i (runDecoded (planAt i).prepare s)).pc =
      (callee i (runDecoded (planAt i).prepare t)).pc := congrArg InstructionObservation.nextPC event
  have link : (callee i (runDecoded (planAt i).prepare s)).readReg64 .lr =
      (callee i (runDecoded (planAt i).prepare t)).readReg64 .lr :=
    (callee_registers i _).1.trans ((congrArg (· + 4#64) timing.2.pc).trans (callee_registers i _).1.symm)
  exact ⟨timing.1, timing.2, input_agrees (input s) (input t) same callPC
    (spA.trans (timing.2.stack.trans spB.symm)) link⟩

private theorem callee_events {i : Fin 24} {s t : Arm64.State} (same : PublicRegisters [] s t) :
    [instructionObservation (callInstr i) s] = [instructionObservation (callInstr i) t] := by
  rw [callInstr, call_observation_public _ same.pc same.stack]

theorem paired_call {base : BitVec 64} {i : Fin 24} {s t : Arm64.State}
    (a : Replay (image base) s [callInstr i] [instructionObservation (callInstr i) s] (callee i s))
    (b : Replay (image base) t [callInstr i] [instructionObservation (callInstr i) t] (callee i t))
    (same : PublicRegisters [] s t) : PairedReplay base s t (callee i s) (callee i t) := by
  exact ⟨_, LinkedReplay.ofCall a, callee_events same ▸ LinkedReplay.ofCall b⟩

theorem InvokedWork.paired {base : BitVec 64} {i : Fin 24} {job : Work}
    {s t outS outT : Arm64.State}
    (x : InvokedWork base i job s outS) (y : InvokedWork base i job t outT)
    (same : PublicRegisters [] s t) : PairedReplay base s t outS outT := by
  obtain ⟨a, _, prepA, callA, ⟨eventsA, workA⟩, _, _⟩ := x.lowered
  obtain ⟨b, _, prepB, callB, ⟨eventsB, workB⟩, _, _⟩ := y.lowered
  obtain ⟨prepares, agreed, input⟩ := paired_prepare prepA prepB same
  have prepA' := LinkedReplay.ofLocal prepA .ladder (checkStraightLine_permitted (prepare_checked i))
  have prepB' := LinkedReplay.ofLocal prepB .ladder (checkStraightLine_permitted (prepare_checked i))
  have prep : PairedReplay base s t a b := ⟨_, prepA', prepares ▸ prepB'⟩
  have call := paired_call callA callB agreed
  have sameInput : PublicRegisters (leafArgs (.work job)) (callee i a) (callee i b) := x.call ▸ input
  have observed : eventsA = eventsB := by
    cases job
    · exact Crypto.Ed25519.Add.ARM64.public_trace workA workB sameInput
    · exact Crypto.Ed25519.Sub.ARM64.public_trace workA workB sameInput
    · exact Crypto.X25519.Mul.Standard.ARM64.public_trace workA workB sameInput
    · exact Crypto.X25519.MulA24.ARM64.public_trace workA workB sameInput
  have work : PairedReplay base (callee i a) (callee i b) outS outT :=
    ⟨_, LinkedReplay.ofLocal workA (.field job) (allWorkLocal job),
      observed ▸ LinkedReplay.ofLocal workB (.field job) (allWorkLocal job)⟩
  exact prep.append (call.append work)

theorem InvokedSwap.paired {base : BitVec 64} {i : Fin 24} {left right : Slot}
    {swapA swapB : Bool} {s t outS outT : Arm64.State}
    (x : InvokedSwap base i left right swapA s outS) (y : InvokedSwap base i left right swapB t outT)
    (same : PublicRegisters [] s t) : PairedReplay base s t outS outT := by
  obtain ⟨a, _, _, prepA, callA, workA⟩ := x.trace
  obtain ⟨b, _, _, prepB, callB, workB⟩ := y.trace
  obtain ⟨prepares, agreed, input⟩ := paired_prepare prepA prepB same
  have prepA' := LinkedReplay.ofLocal prepA .ladder (checkStraightLine_permitted (prepare_checked i))
  have prepB' := LinkedReplay.ofLocal prepB .ladder (checkStraightLine_permitted (prepare_checked i))
  have prep : PairedReplay base s t a b := ⟨_, prepA', prepares ▸ prepB'⟩
  have call := paired_call callA callB agreed
  have sameInput : PublicRegisters [0, 1, 30] (callee i a) (callee i b) := by
    rw [x.first] at input
    exact input
  have flags : needsFlags Crypto.X25519Cswap.ARM64.code = true → (callee i a).pstate = (callee i b).pstate := by
    rw [show needsFlags Crypto.X25519Cswap.ARM64.code = false by decide +kernel]
    simp
  have traces := (replay_public workA workB sameInput flags (by decide +kernel)).1
  have forms := checkStraightLine_permitted Crypto.X25519Cswap.ARM64.image_checked
  have work : PairedReplay base (callee i a) (callee i b) outS outT :=
    ⟨_, LinkedReplay.ofLocal workA .swap forms, traces ▸ LinkedReplay.ofLocal workB .swap forms⟩
  exact prep.append (call.append work)

theorem SwapPairAt.paired {base : BitVec 64} {i j : Fin 24} {swapA swapB : Bool}
    {s t outS outT : Arm64.State}
    (x : SwapPairAt base i j swapA s outS) (y : SwapPairAt base i j swapB t outT)
    (same : PublicRegisters [] s t) : PairedReplay base s t outS outT := by
  obtain ⟨a, swapXA, swapZA⟩ := x.swaps
  obtain ⟨b, swapXB, swapZB⟩ := y.swaps
  have atA := swapXA.effect.stack.trans (swapPrepared_stack i s)
  have atB := swapXB.effect.stack.trans (swapPrepared_stack i t)
  have ready : PublicRegisters [] a b :=
    ⟨swapXA.returned.trans swapXB.returned.symm, atA.trans (same.stack.trans atB.symm), by simp⟩
  exact (swapXA.paired swapXB same).append (swapZA.paired swapZB ready)

theorem WorkCalls.paired {base : BitVec 64} {i length : Nat} {s t outS outT : Arm64.State}
    (x : WorkCalls base i length s outS) (y : WorkCalls base i length t outT)
    (same : PublicRegisters [] s t) (liveS : outS.status = .Running) (liveT : outT.status = .Running) :
    PairedReplay base s t outS outT := by
  induction x generalizing t outT with
  | nil =>
    cases y
    exact ⟨[], .nil _ liveS, .nil _ liveT⟩
  | @cons index count start middle finish bound front rest ih =>
    cases y with
    | @cons _ _ other mid final fits head tail =>
      have pair := front.paired head same
      obtain ⟨_, _, _, _, _, frameA, _⟩ := front.lowered
      obtain ⟨_, _, _, _, _, frameB, _⟩ := head.lowered
      have ready : PublicRegisters [] middle mid :=
        ⟨front.returned.trans head.returned.symm, frameA.sp.trans (same.stack.trans frameB.sp.symm), by simp⟩
      exact pair.append (ih tail ready liveS liveT)

end Crypto.X25519.Ladder.ARM64
