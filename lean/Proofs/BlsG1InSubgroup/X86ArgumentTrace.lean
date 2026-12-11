import Proofs.BlsG1InSubgroup.X86FrameReplay

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Compress.X86_64 (wrapperEvents)
open Crypto.BlsG1Mul.Standard.X86_64 (ScalarPublic)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem scalar_arguments_data (again : Bool) (s : Cpu) (a : Authority) :
    DataGrants a (scalarArgs again) s := by
  cases again <;> exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem field_arguments_data (site : Fin 10) (s : Cpu) (a : Authority) :
    DataGrants a (fieldSetup site) s := by
  fin_cases site <;> exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem field_arguments_public (site : Fin 10) {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents (fieldSetup site) s = wrapperEvents (fieldSetup site) t := by
  let left := (fieldOperands site).1
  let right := (fieldOperands site).2.1
  let dst := (fieldOperands site).2.2
  have shape (q : Cpu) (live : q.ms = none) :
      wrapperEvents (fieldSetup site) q =
        [(q.rip,left.instruction .rdi,[]),
         (q.rip + BitVec.ofNat 64 (left.instruction .rdi).len,right.instruction .rsi,[]),
         (q.rip + BitVec.ofNat 64 (left.instruction .rdi).len + BitVec.ofNat 64 (right.instruction .rsi).len,
           dst.instruction .rdx,[])] := by
    have l := left.metadata .rdi q live
    have r := right.metadata .rsi (step (left.instruction .rdi) q) l.1
    change wrapperEvents [left.instruction .rdi,right.instruction .rsi,dst.instruction .rdx] q = _
    simp only [wrapperEvents, FieldAddress.no_access, Option.getD_some, r.2,l.2]
  rw [shape s ls,shape t lt,pc]

theorem marker_data (s : Cpu) (a : Authority) :
    WrapperData a inputMarkers s ∧ WrapperData a productMarkers s ∧ WrapperData a compareMarkers s :=
  ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩,
   ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩,
   ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩⟩

theorem scalar_arguments_public (again : Bool) {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents (scalarArgs again) s = wrapperEvents (scalarArgs again) t := by
  have shape (q : Cpu) (live : q.ms = none) :
      wrapperEvents (scalarArgs again) q =
        [(q.rip,(scalarArgs again)[0]!,[]),
         (q.rip + (if again then 8 else 3),(scalarArgs again)[1]!,[]),
         (q.rip + (if again then 15 else 10),(scalarArgs again)[2]!,[])] := by
    cases again
    · change [(q.rip,move .rdi .rbx,[]),((step (move .rdi .rbx) q).rip,tableArg 64832#64,[]),
        ((step (tableArg 64832#64) (step (move .rdi .rbx) q)).rip,stackArg .rdx,[])] = _
      rw [move_effect _ _ _ live, table_step _ _ (by exact live)]
      simp only [BitVec.add_assoc]
      rfl
    · change [(q.rip,stackArg .rdi,[]),((step (stackArg .rdi) q).rip,tableArg 64804#64,[]),
        ((step (tableArg 64804#64) (step (stackArg .rdi) q)).rip,move .rdx .rsp,[])] = _
      rw [stack_step _ _ live, table_step _ _ (by exact live)]
      simp only [BitVec.add_assoc]
      rfl
  rw [shape s ls,shape t lt,pc]

theorem markers_public {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    wrapperEvents inputMarkers s = wrapperEvents inputMarkers t ∧
    wrapperEvents productMarkers s = wrapperEvents productMarkers t ∧
    wrapperEvents compareMarkers s = wrapperEvents compareMarkers t := by
  simp [inputMarkers,productMarkers,compareMarkers,markerTest,wrapperEvents,
    step_test_reg_reg .q .rax .rax ls, step_test_reg_reg .q .rax .rax lt,
    step_setcc_reg,ls,lt,pc,Crypto.P256.ModAdd.X86_64.dataAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]

theorem scalar_input_public {adx again : Bool} {base : Val} {s t a b : Cpu}
    (left : ScalarEntry adx again base s a) (right : ScalarEntry adx again base t b)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (point : s.regs.get .rbx = t.regs.get .rbx) :
    ScalarPublic a b := by
  exact ⟨by rw [left.stack,right.stack,stack], by rw [left.point,right.point,point,stack],
    left.scalar.trans right.scalar.symm, by rw [left.output,right.output,stack],
    left.link.trans right.link.symm⟩

#print axioms field_arguments_data
#print axioms scalar_arguments_public
#print axioms markers_public
#print axioms scalar_input_public

end Crypto.BlsG1InSubgroup.X86_64
