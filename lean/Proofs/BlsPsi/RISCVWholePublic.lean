import Proofs.BlsPsi.RISCVCompleteTail

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

namespace Crypto.BlsPsi.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations observations_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked sized_phase_public)
open Crypto.BlsFp2Mul.RISCV64 (copy_six)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)

private theorem quiet_arguments {code : List Crypto.AES128CTR.RISCV64.Op} {s t : CPU}
    (clear : sizedPhaseChecked 400 [] [] code = true)
    (semantics : Crypto.P256.ModAdd.RISCV64.publicPath code = true)
    (pc : s.pc = t.pc) : observations code s = observations code t :=
  sized_phase_public clear semantics pc (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)

theorem coordinate_run_public {base : Addr} {c d : Invocation base} {a b u v : CPU} {l r : List (List Access)}
    (left : CoordinateRun c a u l) (right : CoordinateRun d b v r)
    (ar : AffineReturned c a) (br : AffineReturned d b) (stack : c.cpu.reg 2 = d.cpu.reg 2) : l = r := by
  obtain ⟨m,xn,xm,yn,ym,x,xRight,y,lt⟩ := left.middle
  obtain ⟨n,xn',xm',yn',ym',x',yRight,y',rt⟩ := right.middle
  have head := quiet_arguments (code := multiplierSetup) (by decide +kernel) (by decide +kernel) (ar.pc.trans br.pc.symm)
  rw [lt,rt,head,coordinates_same left.start right.start stack x x' x.negateTrace x'.negateTrace,
    coordinates_same xRight yRight stack y y' y.negateTrace y'.negateTrace]

theorem normalize_trace_public {base : Addr} {c d : Invocation base} {s t : CPU}
    (na : NormalizedCandidate c s) (nb : NormalizedCandidate d t)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) : normalizeTrace s = normalizeTrace t := by
  let a := oneReady s
  let b := oneReady t
  have e := one_arguments s
  have f := one_arguments t
  have prefixPublic := quiet_arguments (code := oneArguments) (by decide +kernel) (by decide +kernel) pc
  have prepPC : a.pc = b.pc := e.2.2.2.1.trans ((congrArg (·+18#64) pc).trans f.2.2.2.1.symm)
  have src : source a = source b := e.1.trans ((congrArg (·+27044#64) pc).trans f.1.symm)
  have dst : target a = target b := e.2.1.trans ((congrArg (·+192#64) sp).trans f.2.1.symm)
  have copy := copy_public na.oneRights nb.oneRights e.2.2.1 f.2.2.1 prepPC src dst 6 (by decide)
  have left := copy_six a e.2.2.1 na.oneRights.targetValid na.oneRights.sourceValid (.inr na.oneRights.disjoint) 6 (by decide)
  have right := copy_six b f.2.2.1 nb.oneRights.targetValid nb.oneRights.sourceValid (.inr nb.oneRights.disjoint) 6 (by decide)
  have beforeZero : (oneCopied s).pc = (oneCopied t).pc := by
    change (Crypto.BlsFp12Conjugate.RISCV64.runCopy a 6).pc = (Crypto.BlsFp12Conjugate.RISCV64.runCopy b 6).pc
    rw [left.pc,right.pc,prepPC]
  have zeroArgs := quiet_arguments (code := zeroArguments) (by decide +kernel) (by decide +kernel) beforeZero
  rw [normalizeTrace,normalizeTrace,prefixPublic,copy,zeroArgs,pc,sp]

private theorem epilogue_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations epilogue s = observations epilogue t := by
  have reads := sized_phase_public leave_windows.1 (by decide +kernel) pc (by
    intro reg h
    change reg ∈ ([2] : List Reg) at h
    obtain rfl := List.mem_singleton.mp h
    exact sp)
  have afterPC : (runDecoded restoreOps s).pc = (runDecoded restoreOps t).pc := by
    rw [linear_run_pc restoreOps _ (by decide +kernel),linear_run_pc restoreOps _ (by decide +kernel),pc]
  have tail := sized_phase_public leave_windows.2 (by decide +kernel) afterPC
    (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  rw [leave_parts,observations_append,observations_append,reads,tail]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem complete_tail_public {base : Addr} {c d : Invocation base} {s t : CPU}
    (p : ThroughCoordinates c s) (q : ThroughCoordinates d t) (same : SamePublic c.cpu d.cpu) :
    tailTrace s = tailTrace t := by
  have stack := p.sp.trans ((congrArg (·-400#64) same.2.1).trans q.sp.symm)
  let na := normalized_candidate p.context p.pc p.sp
  let nb := normalized_candidate q.context q.pc q.sp
  have normals := normalize_trace_public na nb (p.pc.trans q.pc.symm) stack
  let a := normalizedCPU s
  let b := normalizedCPU t
  have pa : BeforeSelect c a (finite c.cpu) :=
    ⟨na.pc,(na.kept 2 (by decide)).trans p.sp,(na.kept 9 (by decide)).trans p.out,
      (na.kept 18 (by decide)).trans p.point,(na.kept 20 (by decide)).trans p.mask,na.context⟩
  have pb : BeforeSelect d b (finite d.cpu) :=
    ⟨nb.pc,(nb.kept 2 (by decide)).trans q.sp,(nb.kept 9 (by decide)).trans q.out,
      (nb.kept 18 (by decide)).trans q.point,(nb.kept 20 (by decide)).trans q.mask,nb.context⟩
  let ea : SelectionEntry c (selectStart s) (finite c.cpu) := (selection_entry pa).2
  let eb : SelectionEntry d (selectStart t) (finite d.cpu) := (selection_entry pb).2
  have choice := quiet_arguments (code := selectArguments) (by decide +kernel) (by decide +kernel) (pa.pc.trans pb.pc.symm)
  have k := many_selected (selectStart s) (selection_rights ea) _ ea.mask ea.count 36 (by decide)
  have z := many_selected (selectStart t) (selection_rights eb) _ eb.mask eb.count 36 (by decide)
  have choose : selectionSchedule (selectStart s).pc ((selectStart s).reg 13)
      ((selectStart s).reg 14) ((selectStart s).reg 15) 36 =
    selectionSchedule (selectStart t).pc ((selectStart t).reg 13)
      ((selectStart t).reg 14) ((selectStart t).reg 15) 36 := by
    rw [ea.pc,eb.pc,ea.old,eb.old,ea.new,eb.new,ea.result,eb.result,scratch_shape,scratch_shape]
    change selectionSchedule (base+238#64) (c.cpu.reg 10) (c.cpu.reg 2-400#64) (c.cpu.reg 11) 36 = _
    rw [same.2.1,same.2.2.1,same.2.2.2.1]
    rfl
  have exitPC : (afterSelect s).pc = (afterSelect t).pc := by
    rw [show (afterSelect s).pc = _ from k.pc,show (afterSelect t).pc = _ from z.pc,ea.pc,eb.pc]
  have exitSP := k.stack.trans (ea.stack.trans ((congrArg (·-400#64) same.2.1).trans (z.stack.trans eb.stack).symm))
  have statusPublic := quiet_arguments (code := statusPacket) (by decide +kernel) (by decide +kernel) exitPC
  have final := epilogue_public
    (show (withStatus (afterSelect s)).pc = (withStatus (afterSelect t)).pc by
      rw [status_form,status_form,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.pc_advance,exitPC])
    (show (withStatus (afterSelect s)).reg 2 = (withStatus (afterSelect t)).reg 2 by
      rw [status_form,status_form]
      simp (config := {decide := true}) only [Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance,if_neg]
      exact exitSP)
  rw [tailTrace,tailTrace,normals,choice,choose,statusPublic,final]

end Crypto.BlsPsi.RISCV64
