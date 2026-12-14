import Proofs.BlsG1AddAffine.X86ADXSerial
import Proofs.BlsG1AddAffine.X86ADXLocalTrace
import Proofs.BlsG1AddAffine.X86ADXTestTrace

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1AddAffine.X86_64.ADX

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (PublicRegisters observations ctrAccesses caller_return_public)
open Crypto.BlsG1Double (pointValue)
open Crypto.HMACSHA256.X86_64 (returnCode popInstruction)
open Crypto.BlsG1Add.Standard.X86_64 (clear_register)

private theorem raw_public {s t : Cpu} (same : SamePublic s t) :
    pointValue (byteView s.mem) (layout s).first = pointValue (byteView t.mem) (layout t).first := by
  rw [BlsG1Double.point_value,BlsG1Double.point_value,same.firstValue]

private theorem infinity_public {s t : Cpu} (same : SamePublic s t) :
    infinityCheck s = infinityCheck t :=
  congrArg (fun p : Nat × Nat × Nat => p.2.2 == 0) (raw_public same)

private theorem projection_public {s t : Cpu} (same : SamePublic s t) (y : Bool) :
    projectionCheck s y = projectionCheck t y := by
  have projected : projectionValues (layout s) (byteView s.mem) = projectionValues (layout t) (byteView t.mem) := by
    unfold projectionValues
    rw [same.firstValue,same.secondValue]
  cases y
  · have x := congrArg Prod.fst (raw_public same)
    change BlsFp2Mul.fieldValue (byteView s.mem) (layout s).first =
      BlsFp2Mul.fieldValue (byteView t.mem) (layout t).first at x
    unfold projectionCheck inputValue inputSlot
    simp [inputRegion,source,BlsFp12Conjugate.slice,BitVec.add_zero,x,projected]
  · have y := congrArg (fun p : Nat × Nat × Nat => p.2.1) (raw_public same)
    change (BlsFp2Mul.fieldValue (byteView s.mem) ((layout s).first+48#64) ==
        (projectionValues (layout s) (byteView s.mem)).2) =
      (BlsFp2Mul.fieldValue (byteView t.mem) ((layout t).first+48#64) ==
        (projectionValues (layout t) (byteView t.mem)).2)
    change BlsFp2Mul.fieldValue (byteView s.mem) ((layout s).first+48#64) =
      BlsFp2Mul.fieldValue (byteView t.mem) ((layout t).first+48#64) at y
    rw [y,projected]

private theorem test_at {base : Val} {a b : Invocation base} {s t : Cpu} (same : SamePublic a.cpu b.cpu)
    (test : Test) (l : AtWrapper a s test.offset) (r : AtWrapper b t test.offset) :
    wrapperEvents test.body s = wrapperEvents test.body t :=
  test_public test (l.ready.pc.trans r.ready.pc.symm)
    (l.ready.pointers.workspace.trans ((congrArg Layout.work same.layout).trans r.ready.pointers.workspace.symm))
    (l.ready.pointers.first.trans ((congrArg Layout.first same.layout).trans r.ready.pointers.first.symm))
    l.ready.live r.ready.live

private theorem two_registers {r q : GPR} {s t : Cpu} (pc : s.rip = t.rip)
    (one : s.regs.get r = t.regs.get r) (two : s.regs.get q = t.regs.get q) :
    PublicRegisters [r,q] s t := by
  refine ⟨pc,?_⟩
  intro r mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl
  exacts [one,two]

private theorem one_register {r : GPR} {s t : Cpu} (pc : s.rip = t.rip)
    (one : s.regs.get r = t.regs.get r) : PublicRegisters [r] s t :=
  ⟨pc,fun _ mem => (List.mem_singleton.mp mem).symm ▸ one⟩

private theorem jump_public {s t : Cpu} (site : Nat) (pc : s.rip = t.rip) :
    wrapperEvents [jump site 0x67f] s = wrapperEvents [jump site 0x67f] t := by
  change [(s.rip,jump site 0x67f,[])] = [(t.rip,jump site 0x67f,[])]
  rw [pc]

private theorem affine_public {base : Val} {a b : Invocation base} {s t : Cpu} {left right : List Event}
    (same : SamePublic a.cpu b.cpu) (l : AtWrapper a s 0x53) (r : AtWrapper b t 0x53)
    (one : AffineTrace a s left) (two : AffineTrace b t right) : left = right := by
  obtain ⟨xyL,zL,rfl⟩ := one.fragments
  obtain ⟨xyR,zR,rfl⟩ := two.fragments
  have dest := congrArg Layout.destination same.layout
  have leftDst := l.ready.pointers.destination.trans (dest.trans r.ready.pointers.destination.symm)
  have rightSrc := l.ready.pointers.second.trans ((congrArg Layout.second same.layout).trans r.ready.pointers.second.symm)
  have phase1 := local_trace (two_registers (l.ready.pc.trans r.ready.pc.symm) leftDst rightSrc)
    copy_public_modules.2.1 xyL.live xyR.live
  have phase2 := local_trace (one_register (xyL.pc.trans xyR.pc.symm) (xyL.dest.trans (dest.trans xyR.dest.symm)))
    copy_public_modules.2.2.1 zL.live zR.live
  rw [phase1,phase2,jump_public _ (zL.pc.trans zR.pc.symm)]

private theorem inverse_public {base : Val} {a b : Invocation base} {s t : Cpu} {left right : List Event}
    (same : SamePublic a.cpu b.cpu) (l : AtWrapper a s 0x28f) (r : AtWrapper b t 0x28f)
    (one : InverseTrace a s left) (two : InverseTrace b t right) : left = right := by
  obtain ⟨xL,yL,zL,rfl⟩ := one.fragments
  obtain ⟨xR,yR,zR,rfl⟩ := two.fragments
  have dest := congrArg Layout.destination same.layout
  have atX := one_register (l.ready.pc.trans r.ready.pc.symm)
    (l.ready.pointers.destination.trans (dest.trans r.ready.pointers.destination.symm))
  have atY := one_register (xL.pc.trans xR.pc.symm) (xL.dest.trans (dest.trans xR.dest.symm))
  have atZ := one_register (yL.pc.trans yR.pc.symm) (yL.dest.trans (dest.trans yR.dest.symm))
  rw [local_trace atX copy_public_modules.2.2.2.1 xL.live xR.live,
    local_trace atY copy_public_modules.2.2.2.2.1 yL.live yR.live,
    local_trace atZ copy_public_modules.2.2.2.2.2 zL.live zR.live,
    jump_public _ (zL.pc.trans zR.pc.symm)]

private theorem double_public {base : Val} {a b : Invocation base} {s t : Cpu} {left right : List Event}
    (same : SamePublic a.cpu b.cpu) (p : AtWrapper a s 0x27f) (q : AtWrapper b t 0x27f)
    (one : DoubleTrace a s left) (two : DoubleTrace b t right) : left = right := by
  obtain ⟨argsL,childL,entryL,outL,callL,seenL,arrivalL,returnL,sameL,transcriptL,rfl⟩ := one.fragments
  obtain ⟨argsR,childR,entryR,outR,callR,seenR,arrivalR,returnR,sameR,transcriptR,rfl⟩ := two.fragments
  have pc := p.ready.pc.trans q.ready.pc.symm
  have sp := p.ready.pointers.workspace.trans ((congrArg Layout.work same.layout).trans q.ready.pointers.workspace.symm)
  have header : argsL = argsR := by
    rw [seenL,seenR,prep_effect s p.ready.live,prep_effect t q.ready.live]
    simp (config := {decide := true}) [doubleArgs,wrapperEvents,Crypto.KzgBitReversal.X86_64.move,
      step_mov_reg_reg,Cpu.getReg,Value.trunc_q,Value.writeView_q,Regs.get_set_ne,p.ready.live,q.ready.live,
      pc,sp,Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]
    change (step (Crypto.Poly1305.X86_64.move .rdi .rbp) s).rip =
      (step (Crypto.Poly1305.X86_64.move .rdi .rbp) t).rip
    rw [Crypto.Poly1305.X86_64.move_effect _ _ _ p.ready.live,
      Crypto.Poly1305.X86_64.move_effect _ _ _ q.ready.live,pc]
  have nested : BlsG1Double.Standard.X86_64.ADX.SamePublic callL.cpu callR.cpu := by
    rw [sameL,sameR]
    exact ⟨arrivalL.pc.trans arrivalR.pc.symm,
      arrivalL.stack.trans ((congrArg (fun l => l.work-8#64) same.layout).trans arrivalR.stack.symm),
      arrivalL.input.trans ((congrArg Layout.first same.layout).trans arrivalR.input.symm),
      arrivalL.output.trans ((congrArg Layout.destination same.layout).trans arrivalR.output.symm),
      arrivalL.link.trans arrivalR.link.symm⟩
  rw [header,BlsG1Double.Standard.X86_64.ADX.transcript_public callL callR nested transcriptL transcriptR,
    jump_public _ (returnL.pc.trans returnR.pc.symm)]

private theorem after_x_public {base : Val} {a b : Invocation base} {s t : Cpu} {e f : List Event}
    (same : SamePublic a.cpu b.cpu) (one : AfterX a s e) (two : AfterX b t f) : e = f := by
  have x := projection_public same false
  have y := projection_public same true
  cases one <;> cases two
  case generic.generic _ _ testL workL readyL doneL _ _ testR workR readyR doneR =>
    have l := readyL.ready.pointers
    have r := readyR.ready.pointers
    have pub := two_registers (readyL.ready.pc.trans readyR.ready.pc.symm)
      (l.destination.trans ((congrArg Layout.destination same.layout).trans r.destination.symm))
      (l.workspace.trans ((congrArg Layout.work same.layout).trans r.workspace.symm))
    rw [stages_public same workL workR,local_trace pub copy_public_modules.1 doneL.live doneR.live]
  case doubles.doubles _ xL yL preL readyL doL _ xR yR preR readyR doR =>
    rw [test_at same .y preL preR,double_public same readyL readyR doL doR]
  case inverse.inverse _ xL yL preL readyL doL _ xR yR preR readyR doR =>
    rw [test_at same .y preL preR,inverse_public same readyL readyR doL doR]
  all_goals exfalso; simp_all

private theorem tail_public {base : Val} {a b : Invocation base} {s t : Cpu} {e f : List Event}
    (same : SamePublic a.cpu b.cpu) (one : BodyTail a s e) (two : BodyTail b t f) : e = f := by
  have zero := infinity_public same
  cases one <;> cases two
  case affine.affine testL readyL emitL testR readyR emitR =>
    exact affine_public same readyL readyR emitL emitR
  case finite.finite _ _ _ testL calcL readyL emitL _ _ _ testR calcR readyR emitR =>
    rw [stages_public same calcL calcR,test_at same .x readyL readyR,after_x_public same emitL emitR]
  all_goals exfalso; simp_all

private theorem release_public (frame : Val) (len : Nat) {s t : Cpu}
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents (returnCode frame len) s = wrapperEvents (returnCode frame len) t := by
  have shape (q : Cpu) : wrapperEvents (returnCode frame len) q = observations (returnCode frame len) q := by
    apply observe_agrees
    intro i h v
    have kind : i ∈ [⟨.bin .add .q (.reg .rsp) (.imm frame),len⟩,popInstruction (.r15,2),
      popInstruction (.r14,2),popInstruction (.r13,2),popInstruction (.r12,2),
      popInstruction (.rbp,1),popInstruction (.rbx,1),⟨.ret,1⟩] := h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at kind
    rcases kind with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [shape,shape]
  exact caller_return_public frame len pc stack ls lt

private theorem end_public {base : Val} {a b : Invocation base} {s t : Cpu} (same : SamePublic a.cpu b.cpu)
    (l : CanReturn a s) (r : CanReturn b t) : wrapperEvents release s = wrapperEvents release t := by
  have pc := l.pc.trans r.pc.symm
  have sp := l.stack.trans ((congrArg Layout.work same.layout).trans r.stack.symm)
  rw [release,wrapper_events_append,wrapper_events_append]
  let one := step zeroResult s
  let two := step zeroResult t
  have ls : one.ms = none := by change (step zeroResult s).ms = _; rw [zeroResult,clear_register _ _ l.live]; exact l.live
  have lt : two.ms = none := by change (step zeroResult t).ms = _; rw [zeroResult,clear_register _ _ r.live]; exact r.live
  have nextPC : one.rip = two.rip := by
    change (step zeroResult s).rip = (step zeroResult t).rip
    rw [zeroResult,clear_register _ _ l.live,clear_register _ _ r.live,pc]
  have nextSP : one.regs.get .rsp = two.regs.get .rsp := by
    change (step zeroResult s).regs.get .rsp = (step zeroResult t).regs.get .rsp
    rw [zeroResult,clear_register _ _ l.live,clear_register _ _ r.live]
    simp (config := {decide := true}) [Regs.get_set_ne,sp]
  change [(s.rip,zeroResult,[])] ++ wrapperEvents (returnCode 632#64 7) one =
    [(t.rip,zeroResult,[])] ++ wrapperEvents (returnCode 632#64 7) two
  rw [pc,release_public _ _ nextPC nextSP ls lt]

theorem transcript_public {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {left right : List Event} (one : Transcript a left) (two : Transcript b right) : left = right := by
  obtain ⟨beforeA,headA,bodyA,canA,rfl⟩ := one.fragments
  obtain ⟨beforeB,headB,bodyB,canB,rfl⟩ := two.fragments
  obtain ⟨tailA,atA,shapeA,rfl⟩ := bodyA.fragments
  obtain ⟨tailB,atB,shapeB,rfl⟩ := bodyB.fragments
  rw [capture_public same a.live b.live,test_at same .infinity atA atB,
    tail_public same shapeA shapeB,end_public same canA canB]

end Crypto.BlsG1AddAffine.X86_64.ADX
