import Proofs.Ed25519PointAdd.ARM64Result
import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.Ed25519FeMul.ARM64Public

namespace Crypto.Ed25519.PointAdd.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay fragment_replay reserveLocals reserve_locals releaseLocals release_locals
  addImm subImm run_append)
open Crypto.AES128CTR.ARM64 (PublicRegisters checkPublicTransfer publicRegister needsFlags public_transfer
  preparedCallEvents prepared_call_public)
open Crypto.HMACSHA256.ARM64 (saveCode frameEnterEvents save_code_events decodedEvents decodedEvents_append
  restoreCode frameReturnEvents restore_code_events)
open Crypto.Ed25519.PublicKey.ARM64 (snapshotCoordinate linkedBranch_effect)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

structure SamePublic {base : Word} (c d : Invocation base) : Prop where
  stack : c.cpu.sp = d.cpu.sp
  input : (inputRegion c.cpu).base = (inputRegion d.cpu).base
  right : (rightRegion c.cpu).base = (rightRegion d.cpu).base
  output : (outputRegion c.cpu).base = (outputRegion d.cpu).base
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr

def observerRegisters : List (BitVec 5) := [0, 1, 2, 13, 14, 15, 19, 30]

def nextPublic (known : List (BitVec 5)) (i : Instr) : List (BitVec 5) :=
  observerRegisters.filter (fun r => ((resultSources i r).map (List.all · (publicRegister known))).getD false)

def observedCode (known : List (BitVec 5)) : List Instr → Bool
  | [] => true
  | i :: tail =>
    checkPublicTransfer known (nextPublic known i) i (needsFlags tail) &&
      observedCode (nextPublic known i) tail

theorem publicReplay {image : Program} {s t s' t' : State} {ops : List Instr}
    {a b : List InstructionObservation} {known : List (BitVec 5)}
    (left : Replay image s ops a s') (right : Replay image t ops b t')
    (same : PublicRegisters known s t) (flags : needsFlags ops = true → s.pstate = t.pstate)
    (checked : observedCode known ops = true) : a = b := by
  induction left generalizing t t' b known with
  | nil => cases right; rfl
  | step _ _ _ rest ih =>
    cases right with
    | step _ _ _ tail =>
      simp only [observedCode, Bool.and_eq_true] at checked
      obtain ⟨head, values, nextFlags⟩ := public_transfer same flags checked.1 rest.running tail.running
      exact congrArg₂ List.cons head (ih tail values nextFlags checked.2)

theorem replayTail {image : Program} {s t : State} {a b : List Instr} {events : List InstructionObservation}
    (run : Replay image s (a ++ b) events t) :
    Replay image (runDecoded a s) b (decodedEvents b (runDecoded a s)) t := by
  induction a generalizing s events with
  | nil => simpa only [List.nil_append, runDecoded] using run.decoded_events ▸ run
  | cons i a ih =>
    cases run with
    | step _ _ _ rest => exact ih rest

def captureHead := saveCode 96#64 ++ [subImm .sp .sp 576#12] ++ pointers
def captureTail := (List.range 4).flatMap (fun i => snapshotCoordinate .x0 (32 * i) (32 * i)) ++
  (List.range 4).flatMap (fun i => snapshotCoordinate .x1 (32 * i) (128 + 32 * i))

theorem captureEntrySplit : entryCode = captureHead ++ captureTail := rfl

theorem captureHeadState (s : State) : runDecoded captureHead s = pointersSet s := rfl

theorem captureHeadEvents {base : Word} (c : Invocation base) :
    decodedEvents captureHead c.cpu =
      frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++
      [instructionObservation (subImm .sp .sp 576#12) (Crypto.HMACSHA256.ARM64.enteredState c.cpu 96#64)] ++
      decodedEvents pointers (Crypto.Poly1305.ARM64.reserveLocals
        (Crypto.HMACSHA256.ARM64.enteredState c.cpu 96#64) 576#12) := by
  have aligned : (c.cpu.sp - 96#64) &&& 15#64 = 0#64 := by
    rw [BitVec.sub_eq_add_neg]
    exact addAligned16 _ _ (beq_iff_eq.mp c.stackAligned) (by decide)
  have save := save_code_events c.cpu 96#64 c.stackAligned aligned c.savedSlotWrite
  have entered := Crypto.HMACSHA256.ARM64.enter_code c.cpu 96#64 c.stackAligned aligned c.savedSlotWrite
  unfold captureHead
  rw [decodedEvents_append, decodedEvents_append, save, run_append, entered]
  rw [show runDecoded [subImm .sp .sp 576#12] (Crypto.HMACSHA256.ARM64.enteredState c.cpu 96#64) = _ from reserve_locals _ _]
  rfl

theorem captureHeadPublic {base : Word} {c d : Invocation base} (same : SamePublic c d) :
    decodedEvents captureHead c.cpu = decodedEvents captureHead d.cpu := by
  rw [captureHeadEvents c, captureHeadEvents d]
  have pc := c.entry.trans d.entry.symm
  simp only [pointers, decodedEvents, instructionObservation, dataAccesses,
    Crypto.HMACSHA256.ARM64.enteredState, reserveLocals, Arm64.State.advancePC,
    Arm64.State.setMem, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.State.readReg, Arm64.State.readReg64, RegFile.read, RegFile.write,
    pc, same.stack]
  rfl

theorem capturePublic {base : Word} {c d : Invocation base} (same : SamePublic c d) :
    decodedEvents entryCode c.cpu = decodedEvents entryCode d.cpu := by
  have a := captureReplay c
  have b := captureReplay d
  rw [captureEntrySplit] at a b ⊢
  have ta := replayTail a
  have tb := replayTail b
  rw [captureHeadState] at ta tb
  have p := pointer_geometry c
  have q := pointer_geometry d
  have known : PublicRegisters [0, 1, 15] (pointersSet c.cpu) (pointersSet d.cpu) := by
    refine ⟨p.2.2.2.2.2.2.1.trans q.2.2.2.2.2.2.1.symm, by rw [p.1, q.1, same.stack], ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact p.2.1.trans (same.input.trans q.2.1.symm)
    · exact p.2.2.1.trans (same.right.trans q.2.2.1.symm)
    · exact p.2.2.2.2.1.trans ((p.1.trans ((congrArg (· - 672#64) same.stack).trans q.1.symm)).trans q.2.2.2.2.1.symm)
  have tail := publicReplay ta tb known (fun h => by cases (show False from by exact (by decide : needsFlags captureTail ≠ true) h)) (by decide +kernel)
  rw [decodedEvents_append, decodedEvents_append, captureHeadState, captureHeadState, captureHeadPublic same, tail]

theorem slotPublic {base : Word} {s t : State} (stack : s.sp = t.sp) (out : s.readReg64 .x19 = t.readReg64 .x19) (slot : Slot) :
    slotAddress base s slot = slotAddress base t slot := by cases slot <;> simp only [slotAddress, stack, out]

theorem stagePublic {base : Word} {c d : Invocation base} {s t : State} (same : SamePublic c d)
    (i : Cursor) (left : StageBoundary c s i) (right : StageBoundary d t i) :
    preparedCallEvents (argumentCode i) (displacement i) s =
      preparedCallEvents (argumentCode i) (displacement i) t ∧
    PublicRegisters [0, 1, 2, 30] (childEntry i s) (childEntry i t) := by
  have pc := left.pc.trans right.pc.symm
  have sp : s.sp = t.sp := left.stack.trans ((congrArg (· - 672#64) same.stack).trans right.stack.symm)
  have out := left.out.trans (same.output.trans right.out.symm)
  have known : PublicRegisters [19] s t := ⟨pc, sp, fun r h => by
    obtain rfl := List.mem_singleton.mp h
    exact out⟩
  have single (u : State) (live : u.status = .Running) : (prepared i u).status = .Running := by
    have r := arguments i u
    exact (linkedBranch_effect (prepared i u) (displacement i)).status.symm.trans (r.status.trans live)
  obtain ⟨_, a⟩ := fragment_replay (calls_decode i).1 left.pc left.text (single s left.live)
  obtain ⟨_, b⟩ := fragment_replay (calls_decode i).1 right.pc right.text (single t right.live)
  have args := publicReplay a b known
    (fun h => ((show needsFlags (argumentCode i) ≠ true by fin_cases i <;> decide +kernel) h).elim) (by fin_cases i <;> decide +kernel)
  rw [a.decoded_events, b.decoded_events] at args
  have p := arguments i s
  have q := arguments i t
  have preparedPC : (prepared i s).pc = (prepared i t).pc := by rw [p.preparedPC, q.preparedPC, pc]
  have preparedSP : (prepared i s).sp = (prepared i t).sp := by
    change (childEntry i s).sp = (childEntry i t).sp
    exact p.stack.trans (sp.trans q.stack.symm)
  refine ⟨prepared_call_public _ args preparedPC preparedSP,
    ⟨by rw [p.pc, q.pc, pc], p.stack.trans (sp.trans q.stack.symm), ?_⟩⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> subst r
  · exact left.leftArgument.trans ((slotPublic sp out _).trans right.leftArgument.symm)
  · exact left.rightArgument.trans ((slotPublic sp out _).trans right.rightArgument.symm)
  · exact left.dstArgument.trans ((slotPublic sp out _).trans right.dstArgument.symm)
  · rw [show (childEntry i s).readReg64 (.gpr 30) = _ from p.link,
      show (childEntry i t).readReg64 (.gpr 30) = _ from q.link, pc]

end Crypto.Ed25519.PointAdd.ARM64
