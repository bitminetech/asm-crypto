import Proofs.Ed25519FePow.ARM64LinkedRound

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded addWithCarry64_sub)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine)
open Crypto.ChaCha20.ARM64 (execute)


private def observeDecoded : List Arm64.Instr → Arm64.State → List InstructionObservation
  | [], _ => []
  | instruction :: tail, s => instructionObservation instruction s ::
      observeDecoded tail (Arm64.execInstWithSvc Arm64.noSyscalls instruction s)

private theorem observations_exact {image : Arm64.Program} {s out : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (ran : Replay image s code events out) :
    events = observeDecoded code s := by
  induction ran with
  | nil => rfl
  | step _ _ _ _ ih => simp only [observeDecoded, ih]; rfl

private theorem latch_stack (s : State) : (runDecoded powerLatch s).sp = s.sp := by
  let t := execute (.addSubImm .W64 .SUBS .x20 .x20 1#12 false) s
  change (if ConditionHolds .GE t.pstate then t.setPC (t.pc + (-72#64)) else t.advancePC).sp = _
  split <;> rfl

private theorem counterCondition :
    ∀ i : Fin 255,
      Arm64.ConditionHolds .GE (Arm64.AddWithCarry64 (BitVec.ofNat 64 i.val) (~~~1#64) true).2 =
        decide (0 < i.val) := by decide +kernel

def powerLatchEvents (pc sp : Word) (i : Fin 255) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, if 0 < i.val then pc - 68#64 else pc + 8#64, sp, sp, []⟩]

set_option maxRecDepth 8192 in
theorem powerLatch_observes (s : Arm64.State) (i : Fin 255) (counter : s.readReg64 .x20 = BitVec.ofNat 64 i.val) :
    observeDecoded powerLatch s = powerLatchEvents s.pc s.sp i := by
  let arithmetic : Arm64.Instr := .addSubImm .W64 .SUBS .x20 .x20 1#12 false
  let branch : Arm64.Instr := .bCond .GE (-72#64)
  let next := execute arithmetic s
  have readyPC : next.pc = s.pc + 4#64 := rfl
  have readySP : next.sp = s.sp := rfl
  have flags : next.pstate = (Arm64.AddWithCarry64 (s.readReg64 .x20) (~~~1#64) true).2 := rfl
  have taken : Arm64.ConditionHolds .GE next.pstate = decide (0 < i.val) := by rw [flags, counter, counterCondition]
  have resultPC : (runDecoded powerLatch s).pc = if 0 < i.val then s.pc - 68#64 else s.pc + 8#64 := by
    change (if Arm64.ConditionHolds .GE next.pstate then next.setPC (next.pc + (-72#64)) else next.advancePC).pc = _
    rw [taken]
    by_cases more : 0 < i.val <;> simp only [more, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
    · change next.pc + (-72#64) = s.pc - 68#64
      rw [readyPC, BitVec.sub_eq_add_neg, BitVec.add_assoc, show 4#64 + (-72#64) = -68#64 from rfl]
    · change next.pc + 4#64 = s.pc + 8#64
      rw [readyPC, BitVec.add_assoc, show 4#64 + 4#64 = 8#64 from rfl]
  have resultSP := latch_stack s
  change [instructionObservation arithmetic s, instructionObservation branch next] = _
  change [InstructionObservation.mk s.pc next.pc s.sp next.sp [],
    InstructionObservation.mk next.pc (runDecoded powerLatch s).pc next.sp (runDecoded powerLatch s).sp []] = _
  rw [readyPC, readySP, resultPC, resultSP]
  rfl

theorem powerLatch_public {s t : Arm64.State} (i : Fin 255)
    (left : s.readReg64 .x20 = BitVec.ofNat 64 i.val) (right : t.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    observeDecoded powerLatch s = observeDecoded powerLatch t := by
  rw [powerLatch_observes s i left, powerLatch_observes t i right, pc, sp]

theorem powerLatch_replaysPublic {base : Word} {s : Arm64.State} (i : Fin 255)
    (counter : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (pc : s.pc = base + 140#64) (code : (powerProgram base).CodeLoaded s.mem)
    (running : (runDecoded powerLatch s).status = .Running) :
    Replay (powerProgram base) s powerLatch (powerLatchEvents s.pc s.sp i) (runDecoded powerLatch s) := by
  have checked : checkStraightLine powerProgram 140 powerLatch = true := by decide +kernel
  obtain ⟨events, path⟩ := fragment_replay checked pc code running
  rw [observations_exact path, powerLatch_observes s i counter] at path
  exact path

theorem latch_site (s : State) (i : Fin 255) (counter : s.readReg64 .x20 = BitVec.ofNat 64 i.val) :
    (runDecoded powerLatch s).pc = if 0 < i.val then s.pc - 68#64 else s.pc + 8#64 := by
  have h := congrArg (fun xs : List InstructionObservation => xs[1]?.map InstructionObservation.nextPC)
    (powerLatch_observes s i counter)
  exact Option.some.inj h

theorem latch_counter (s : State) :
    (runDecoded powerLatch s).readReg64 .x20 = s.readReg64 .x20 - 1#64 := by
  let next := ((s.writeReg64 .x20 (s.readReg64 .x20 - 1#64)).setPState
    (AddWithCarry64 (s.readReg64 .x20) (~~~1#64) true).2).advancePC
  have subtract : execute (.addSubImm .W64 .SUBS .x20 .x20 1#12 false) s = next := by
    change ((s.writeReg64 .x20 (AddWithCarry64 (s.readReg64 .x20) (~~~1#64) true).1).setPState
      (AddWithCarry64 (s.readReg64 .x20) (~~~1#64) true).2).advancePC = _
    rw [addWithCarry64_sub]
  change (execute (.bCond .GE (-72#64)) (execute (.addSubImm .W64 .SUBS .x20 .x20 1#12 false) s)).readReg64 .x20 = _
  rw [subtract]
  change (if ConditionHolds .GE next.pstate then next.setPC (next.pc + (-72#64)) else next.advancePC).readReg64 .x20 = _
  split <;> rfl

end Crypto.Ed25519.FePow.ARM64
