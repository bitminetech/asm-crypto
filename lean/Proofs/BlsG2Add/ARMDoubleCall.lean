import Proofs.BlsG2Add.ARMDoubling
import Proofs.BlsG2Double.ARMPlatform
import Proofs.BlsG2Add.ARMPlanRun

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Add.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay call_state fragment_replay checkStraightLine_permitted)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsG2Double (pointValue readPoint)
open Crypto.BlsFp12Mul.ARM64 (view_reg view_sp view_live view_pc view_mem)
open Crypto.HMACSHA256.ARM64 (savedRegister)

def doubleArguments : List Instr := [address .x0 (.first 0),address .x1 (.temporary 0)]

def doubleCall : Instr := .bl (BitVec.ofInt 64 (arm64DoubleDelta-824))

def beforeDouble (s : State) : State := runDecoded doubleArguments s

def enteredDouble (s : State) : State := execute doubleCall (beforeDouble s)

structure DoubleArrival (before entry : State) : Prop where
  memory : entry.mem = before.mem
  firstMask : entry.readReg64 .x22 = before.readReg64 .x22
  secondMask : entry.readReg64 .x23 = before.readReg64 .x23

theorem enter_double {base : Word} (c : Invocation base) {s : State}
    (ready : AtWrapper base c.cpu s 816) (canonical : ∀ j, reduced (inputValue (layout c.cpu) s.mem false j)) :
    ∃ head, Replay (Image.wrapper.program base) s doubleArguments head (beforeDouble s) ∧
      LinkedExecution base s (head ++ [instructionObservation doubleCall (beforeDouble s)]) (enteredDouble s) ∧
      AtDouble base c.cpu (enteredDouble s) ∧ DoubleArrival s (enteredDouble s) := by
  let start := beforeDouble s
  let inCall := enteredDouble s
  have a : start.readReg64 .x0 = (layout c.cpu).first ∧ start.readReg64 .x1 = (layout c.cpu).work ∧
      start.pc = s.pc+8#64 ∧ start.mem = s.mem ∧ start.sp = s.sp ∧ start.status = s.status ∧
      start.readReg64 .x19 = s.readReg64 .x19 ∧ start.readReg64 .x20 = s.readReg64 .x20 ∧
      start.readReg64 .x21 = s.readReg64 .x21 ∧ start.readReg64 .x22 = s.readReg64 .x22 ∧
      start.readReg64 .x23 = s.readReg64 .x23 := by
    simp [start,beforeDouble,doubleArguments,address,runDecoded,Crypto.Poly1305.ARM64.addImm,Arm64.execInstWithSvc,
      Arm64.execAddSubImm,Arm64.evalAddSub,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
      State.advancePC,State.setPC,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.x0,Arm64.Reg.x1,
      Arm64.Reg.x19,Arm64.Reg.x20,Arm64.Reg.x21,Arm64.Reg.x22,Arm64.Reg.x23,
      addWithCarry64_add,BitVec.add_assoc,ready.pointers.work,ready.pointers.first]
    exact ready.pointers.first
  obtain ⟨src,out,pc,mem,sp,live,p,q,d,mx,my⟩ := a
  have atCall : start.pc = base+824#64 := by rw [pc,ready.pc,BitVec.add_assoc]; rfl
  have atEntry : inCall.pc = doubleBase base := by
    unfold inCall enteredDouble doubleCall doubleBase
    rw [call_state]
    change start.pc+BitVec.ofInt 64 (arm64DoubleDelta-824) = _
    rw [atCall,BitVec.add_assoc]
    congr 1
  have returnLink : inCall.readReg64 .lr = base+828#64 := by
    unfold inCall enteredDouble doubleCall
    rw [call_state]
    change start.pc+4#64 = base+828#64
    rw [atCall,BitVec.add_assoc]
    rfl
  have landing : inCall.mem = s.mem := mem
  have liveEntry : inCall.status = .Running := live.trans ready.live
  have frontCode := entry_and_double.2.1
  obtain ⟨head,front⟩ := fragment_replay frontCode ready.pc (ready.code .wrapper) (live.trans ready.live)
  have args := replay_linked (routine := .wrapper) front (checkStraightLine_permitted frontCode)
  have branch := fetched_call (base := base) (site := 824) atCall (by decide) (live.trans ready.live)
    ((LinkedExecution.keeps_code args ready.code) .wrapper) entry_and_double.2.2
  have run := args.append branch
  have ctx : Context base c.cpu inCall := by
    constructor <;> rw [landing]
    exacts [ready.context.perms,ready.context.readable,ready.context.modulus,ready.context.inverse,ready.context.squared,ready.context.squareModulus,ready.context.squareInv]
  have pts : Pointers (layout c.cpu) inCall := by
    exact ⟨p.trans ready.pointers.first,q.trans ready.pointers.second,d.trans ready.pointers.dst,
      sp.trans ready.pointers.work⟩
  exact ⟨head,front,run,⟨pts,liveEntry,LinkedExecution.keeps_code run ready.code,ctx,
    by rw [landing]; exact canonical,atEntry,src,out,returnLink⟩,⟨landing,mx,my⟩⟩

structure Doubled {base : Word} (c : Invocation base) (s out : State) : Prop where
  ready : AtWrapper base c.cpu out 828
  value : pointValue out.mem (layout c.cpu).work =
    BlsG2Double.reference (readPoint s.mem (layout c.cpu).first)
  platform : Crypto.AES128CTR.ARM64.RegisterFrame (fun i => i == 18) s out
  keepsX : out.readReg64 .x22 = s.readReg64 .x22
  keepsY : out.readReg64 .x23 = s.readReg64 .x23
  frame : ∀ p, ¬(BlsG2Double.ARM64.stackRegion s).Contains p → ¬(doubleRegion c.cpu).Contains p →
    out.mem.cells p = s.mem.cells p

theorem run_double {base : Word} (c : Invocation base) {s : State} (ready : AtDouble base c.cpu s) :
    ∃ out events restricted, LinkedExecution base s events out ∧
      BlsG2Double.ARM64.Transcript (doubleBase base) (doubleInvocation c ready).cpu restricted events ∧
      Doubled c s out := by
  let call := doubleInvocation c ready
  obtain ⟨out,events,restricted,path,route,effect,small,frame⟩ := double_path c ready
  have caller := effect.caller
  have returned : out.pc = base+828#64 := by
    have ret := caller.returns
    change restricted.pc = s.readReg64 .lr at ret
    rwa [small,view_pc,ready.lr] at ret
  have works : out.sp = (layout c.cpu).work := by
    have stack := caller.stack
    change restricted.sp = s.sp at stack
    rw [small,view_sp] at stack
    exact stack.trans ready.pointers.work
  have live : out.status = .Running := by
    have remains := caller.live
    rwa [small,view_live] at remains
  have retained := BlsG2Double.ARM64.transcript_frame route
  rw [small] at retained
  have preserved (i : Fin 4) : out.readReg64 (BlsG2Double.ARM64.savedReg i.val) =
      s.readReg64 (BlsG2Double.ARM64.savedReg i.val) := by
    have held := caller.saved i
    rw [small] at held
    exact held
  have pts : Pointers (layout c.cpu) out :=
    ⟨(preserved 2).trans ready.pointers.first,(preserved 3).trans ready.pointers.second,
      (retained.regs 21#5 (by decide)).trans ready.pointers.dst,works⟩
  have writes (p : Word) (awayStack : ¬(BlsG2Double.ARM64.stackRegion s).Contains p)
      (awayDouble : ¬(doubleRegion c.cpu).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply frame p
    intro hit
    rcases hit with output | stack
    · change (BlsG2Double.pointRegion (s.readReg64 .x1)).Contains p at output
      rw [ready.dst] at output
      exact awayDouble output
    · exact awayStack stack
  have context := ready.context.advance c path (by
    intro p hit
    apply writes p
    · rw [double_stack ready]
      intro h
      have wide := Crypto.BlsFp12Conjugate.slice_inside _ 544 896 c.stackValid (by change _ ≤ 2592; decide)
        (by decide) p h
      rcases hit with pool | squared | ⟨op, table⟩
      · exact c.stackPool p ⟨wide,pool⟩
      · exact c.stackSquared p ⟨wide,squared⟩
      · exact c.stackSquarePool op p ⟨wide,table⟩
    · intro h
      have wide : (stackRegion c.cpu).Contains p := by
        rw [double_region_slice] at h
        exact Crypto.BlsFp12Conjugate.slice_inside _ 1440 288 c.stackValid (by change _ ≤ 2592; decide)
          (by decide) p h
      rcases hit with pool | squared | ⟨op, table⟩
      · exact c.stackPool p ⟨wide,pool⟩
      · exact c.stackSquared p ⟨wide,squared⟩
      · exact c.stackSquarePool op p ⟨wide,table⟩)
  have platform : Crypto.AES128CTR.ARM64.RegisterFrame (fun i => i == 18) s out :=
    ⟨fun r h => retained.regs r (by simp only [beq_iff_eq] at h; simp [BlsG2Double.ARM64.protectedRegister,h]),retained.vectors,retained.fpsr,retained.threadPointer⟩
  refine ⟨out,events,restricted,path,route,⟨⟨pts,returned,live,LinkedExecution.keeps_code path ready.loaded,context⟩,
    ?_,platform,retained.regs 22#5 (by decide),retained.regs 23#5 (by decide),writes⟩⟩
  have answer := effect.value
  change pointValue restricted.mem (s.readReg64 .x1) =
    BlsG2Double.reference (readPoint (BlsFp12Mul.ARM64.view (nestedScope base s) s).mem (s.readReg64 .x0)) at answer
  rw [small,view_mem,view_mem] at answer
  simp only [pointValue,readPoint,readFp2_restricted,ready.dst,ready.src] at answer ⊢
  exact answer

end Crypto.BlsG2Add.ARM64
