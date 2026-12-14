import Proofs.BlsFp12Frobenius.ARMConjugateReplay

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2 fp2Region)
open Crypto.BlsFpNeg (negateWords)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay)

structure ScratchLane (base : Word) (initial before s : Arm64.State) (i : Fin 6) : Prop where
  pointers : Pointers base initial s i.val
  offset : s.readReg64 .x23 = BitVec.ofNat 64 (96 * i.val)
  power : s.readReg64 .x24 = BitVec.ofNat 64 (degree i).val
  pc : s.pc = base + 108#64
  live : s.status = .Running
  value : let lane := readFp2 before.mem (laneAddr (input initial) i)
    readFp2 s.mem (scratch initial) = ⟨lane.c0, negateWords lane.c1⟩
  canonical : (readFp2 before.mem (laneAddr (input initial) i)).canonical
  frame : ∀ p, ¬(work initial).Contains p → s.mem.cells p = before.mem.cells p

structure CompletedLane (base : Word) (initial before s : Arm64.State) (i : Fin 6) : Prop where
  pointers : Pointers base initial s i.val
  pc : s.pc = base + 128#64
  live : s.status = .Running
  zero : s.readReg64 .x0 = 0#64
  memory : LaneFlow (input initial) (output initial) (stack initial) i before.mem s.mem
  saved : ∀ p, (spill initial).Contains p → s.mem.cells p = before.mem.cells p

def multiplyPrepared (s : Arm64.State) := runDecoded readyMultiply s
def multiplyCalled (s : Arm64.State) := execute callMultiply (multiplyPrepared s)

structure ProductTrace (base : Word) (initial start out : Arm64.State) (i : Fin 6)
    (events : List InstructionObservation) : Prop where
  operandsReady : MultiplyReady base initial (multiplyCalled start) i
  callSite : (multiplyPrepared start).pc = base + 124#64
  callStack : (multiplyPrepared start).sp = scratch initial
  childLink : (multiplyCalled start).readReg64 .lr = base + 128#64
  replay : ∃ childEvents, Replay (Image.multiply.program base) (multiplyCalled start) BlsFp2MulStandard.ARM64.code childEvents out ∧
    events = decodedEvents readyMultiply start ++
    (instructionObservation callMultiply (multiplyPrepared start) :: childEvents)

private theorem link_aligned {base ptr : Word} (pc : ptr = base + 128#64) (aligned : base.toNat % 4 = 0) :
    ptr.toNat % 4 = 0 := by
  rw [pc, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod _ _ 4, aligned]
  decide +kernel

attribute [local irreducible] runDecoded

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem product_stage {base : Word} (c : Invocation base) {before s : Arm64.State} (i : Fin 6)
    (ready : ScratchLane base c.cpu before s i)
    (baseAligned : base.toNat % 4 = 0)
    {earlier : List InstructionObservation}
    (prior : LinkedExecution base c.cpu earlier s)
    (stable : TablesStable base c.cpu.mem s.mem) :
    ∃ out events, LinkedExecution base s events out ∧ CompletedLane base c.cpu before out i ∧
      events.length = 5 + BlsFp2MulStandard.ARM64.code.length ∧ ProductTrace base c.cpu s out i events := by
  let prepared := runDecoded readyMultiply s
  let called := execute callMultiply prepared
  have p := prepareMultiply_effect s i ready.power ready.offset
  have regs := multiply_arguments s i ready.power ready.offset
  have atCall : prepared.pc = base + 124#64 := by
    change (runDecoded readyMultiply s).pc = _
    rw [p.2.2.2.2.1, ready.pc, BitVec.add_assoc]
    rfl
  have prepLive : prepared.status = .Running := p.2.2.2.2.2.1.trans ready.live
  have callMem : called.mem = s.mem := regs.2.2.2.1
  have callPC := multiply_jump base prepared atCall
  obtain ⟨prefixEvents, toCall, prefixLength, prefixEventsExact⟩ := fragment_execution (f := .prepareMultiply) ready.pc
    (prior.loaded c.placed .wrapper) prepLive
  have callPath : LinkedExecution base prepared [instructionObservation callMultiply prepared] called :=
    fetched_call atCall (by decide : 124 < 2^64) prepLive
      ((prior.append toCall).loaded c.placed .wrapper) multiply_site
  have arrived := (prior.append toCall).append callPath
  have inCall : MultiplyReady base c.cpu called i := {
    pc := callPC.1
    live := regs.2.2.2.2.1.trans ready.live
    placed := arrived.loaded c.placed .multiply
    dst := regs.1.trans (congrArg (fun x => laneAddr x i) ready.pointers.result)
    src := regs.2.1.trans ready.pointers.stack
    factor := regs.2.2.1.trans (congrArg (fun x => laneAddr x (degree i)) ready.pointers.gamma)
    stack := regs.2.2.2.2.2.trans ready.pointers.stack
    link := link_aligned callPC.2 baseAligned
    read := fun p => arrived.keeps_read p 1
    write := fun p => arrived.keeps_write p 1
    conjugate := by rw [callMem, ready.value]; exact conjugate_canonical _ ready.canonical
    factorValue := by rw [callMem]; exact TablesStable.factor c stable _
    modulus := by rw [callMem]; exact TablesStable.modulus c stable
    inverse := by rw [callMem]; exact TablesStable.inverse c stable
    square := by rw [callMem]; exact TablesStable.square c stable
  }
  let child := multiply_args c i inCall
  obtain ⟨childEvents, mulPath, mul, childLength, childReplay⟩ := product_effect child
  let out := runDecoded BlsFp2MulStandard.ARM64.code called
  have actual : ProductEffect called out := mul
  have kept : Pointers base c.cpu out i.val := by
    have keep (r : Fin 4) :
        out.readReg64 (.gpr (BitVec.ofNat 5 (19+r.val))) =
          s.readReg64 (.gpr (BitVec.ofNat 5 (19+r.val))) := by
      have keptChild := congrFun actual.abi.nonvolatile (⟨1+r.val, by have := r.isLt; omega⟩ : Fin 13)
      have callReg : called.readReg64 (.gpr (BitVec.ofNat 5 (19+r.val))) =
          prepared.readReg64 (.gpr (BitVec.ofNat 5 (19+r.val))) := by
        fin_cases r <;>
          simp (config := {decide := true}) [called, callMultiply, Crypto.Poly1305.ARM64.call_state,
            Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
      have prepReg := (prepare_multiply_frame s).regs (BitVec.ofNat 5 (19+r.val)) (by fin_cases r <;> decide +kernel)
      have childReg : out.readReg64 (.gpr (BitVec.ofNat 5 (19+r.val))) =
          called.readReg64 (.gpr (BitVec.ofNat 5 (19+r.val))) := by
        fin_cases r <;> exact keptChild
      exact childReg.trans (callReg.trans prepReg)
    exact ⟨(keep 0).trans ready.pointers.result, (keep 1).trans ready.pointers.operand,
      (keep 2).trans ready.pointers.gamma, (keep 3).trans ready.pointers.counter,
      actual.abi.stack.trans inCall.stack⟩
  refine ⟨out, _, toCall.append (callPath.append mulPath), ⟨kept, actual.ret.trans callPC.2, actual.live, (BlsFp2MulStandard.ARM64.full_serial child).status, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have answer := actual.value
      rw [inCall.dst, inCall.src, inCall.factor, inCall.factorValue, callMem, ready.value,
        conjugate_words _ ready.canonical] at answer
      exact answer
    · intro p outsideStack outsideOutput
      have childAway : ¬(BlsFp2MulStandard.ARM64.stackRegion called).Contains p := by
        rw [child_allocated inCall.stack]
        exact fun hit => outsideStack (child_inside c p hit)
      have dstAway : ¬(fp2Region (called.readReg64 .x2)).Contains p := by rwa [inCall.dst]
      have scratchAway : ¬(work c.cpu).Contains p := fun hit => outsideStack (work_inside c p hit)
      exact (actual.frame p dstAway childAway).trans
        ((congrArg (fun m : Arm64.Memory => m.cells p) callMem).trans (ready.frame p scratchAway))
  · intro p saved
    have childAway : ¬(BlsFp2MulStandard.ARM64.stackRegion called).Contains p := by
      rw [child_allocated inCall.stack]
      exact fun hit => child_spill c p ⟨hit, saved⟩
    have dstAway : ¬(fp2Region (called.readReg64 .x2)).Contains p := by
      rw [inCall.dst]
      exact fun hit => c.stackOutput p ⟨spill_inside c p saved, lane_inside c.outputValid i p hit⟩
    have workAway : ¬(work c.cpu).Contains p := fun hit => work_spill c p ⟨hit, saved⟩
    exact (actual.frame p dstAway childAway).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) callMem).trans (ready.frame p workAway))

  · rw [List.length_append, List.length_append, prefixLength, childLength]
    rfl
  · refine ⟨inCall, atCall, p.2.2.2.2.2.2.trans ready.pointers.stack, callPC.2, childEvents, childReplay, ?_⟩
    rw [prefixEventsExact]
    rfl


end Crypto.BlsFp12Frobenius.ARM64
