import Proofs.BlsG1InSubgroup.X86ProductProbe

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (Operation)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (Fp G1)
open scoped EthLib.Cryptography.Bls.Fp

set_option maxRecDepth 16000

def fieldArguments (p q : G1 Fp) (i : Fin 10) : Fp × Fp :=
  let a := q.z * q.z
  let b := p.z * p.z
  let az := a * q.z
  let bz := b * p.z
  [(q.z,q.z), (p.z,p.z), (p.x,G1.beta), (p.x * G1.beta,a), (q.x,b),
    (a,q.z), (b,p.z), (p.y,az), (q.y,bz), (p.y * az,q.y * bz)][i.val]!

def fieldOperation (i : Fin 10) : Operation := if i = 9 then .add else .mul

def afterField (p q : G1 Fp) : Nat → Values
  | 0 => initialValues p q
  | n+1 =>
    if within : n < 10 then
      let site : Fin 10 := ⟨n,within⟩
      let operands := fieldArguments p q site
      setSlot (afterField p q n) (fieldOperands site).2.2.slot ((fieldOperation site).field operands.1 operands.2)
    else afterField p q n

theorem field_arguments_known (p q : G1 Fp) (i : Fin 10) :
    afterField p q i.val (fieldOperands i).1.slot = some (fieldArguments p q i).1 ∧
      afterField p q i.val (fieldOperands i).2.1.slot = some (fieldArguments p q i).2 := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

private theorem after_field_step (p q : G1 Fp) (site : Fin 10) :
    afterField p q (site.val+1) = setSlot (afterField p q site.val) (fieldOperands site).2.2.slot
      ((fieldOperation site).field (fieldArguments p q site).1 (fieldArguments p q site).2) := by
  simp only [afterField,dif_pos site.isLt,Fin.eta]

theorem x_values_computed (p q : G1 Fp) :
    afterField p q 5 (.work 288) = some ((p.x * G1.beta) * (q.z * q.z)) ∧
      afterField p q 5 (.work 240) = some (q.x * (p.z * p.z)) := ⟨rfl,rfl⟩

theorem sum_computed (p q : G1 Fp) :
    afterField p q 10 (.work 144) = some (p.y * ((q.z * q.z) * q.z) + q.y * ((p.z * p.z) * p.z)) := rfl

structure FieldContext {adx : Bool} {base : Val} (a b : Invocation adx base) : Prop where
  imageA : FieldImage a
  imageB : FieldImage b
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  point : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi

def fieldCount (adx : Bool) (site : Fin 10) : Nat :=
  4 + if site = 9 then addCount else mulCount adx

structure PairFieldState {adx : Bool} {base : Val} (a b : Invocation adx base)
    (gateA gateB : Bool) (atOffset n : Nat) (s t : Cpu) (events : List Event) (steps : Nat) : Prop where
  left : LinkedReplay (linkedFamily adx base) a.clipped a.cpu events s
  right : LinkedReplay (linkedFamily adx base) b.clipped b.cpu events t
  first : FieldPosition a s gateA
  second : FieldPosition b t gateB
  pcA : s.rip = base + BitVec.ofNat 64 atOffset
  pcB : t.rip = base + BitVec.ofNat 64 atOffset
  valuesA : Realizes base s (afterField (initialPoint a) (multipliedPoint (initialPoint a)) n)
  valuesB : Realizes base t (afterField (initialPoint b) (multipliedPoint (initialPoint b)) n)
  count : events.length = steps

theorem field_step_pair {adx : Bool} {base : Val} {a b : Invocation adx base}
    (ctx : FieldContext a b) (site : Fin 10) {gateA gateB : Bool} {s t : Cpu} {events : List Event} {steps : Nat}
    (before : PairFieldState a b gateA gateB (fieldSetupOffset site) site.val s t events steps) {next : Nat}
    (offset : next = callOffset adx (fieldCallSite site) + 5) :
    ∃ x y tail, PairFieldState a b gateA gateB next (site.val+1) x y (events ++ tail) (steps + fieldCount adx site) := by
  have aPos : AtField a site s := ⟨before.pcA,before.first.live,before.first.stack,before.first.point⟩
  have bPos : AtField b site t := ⟨before.pcB,before.second.live,before.second.stack,before.second.point⟩
  have stack : s.regs.get .rsp = t.regs.get .rsp := by rw [aPos.stack,bPos.stack,ctx.stack]
  have point : s.regs.get .rbx = t.regs.get .rbx := by rw [aPos.point,bPos.point,ctx.point]
  have left := field_arguments_known (initialPoint a) (multipliedPoint (initialPoint a)) site
  have right := field_arguments_known (initialPoint b) (multipliedPoint (initialPoint b)) site
  have aBoundL := before.valuesA.bound (field_aligned site).1 left.1
  have aBoundR := before.valuesA.bound (field_aligned site).2.1 left.2
  have bBoundL := before.valuesB.bound (field_aligned site).1 right.1
  have bBoundR := before.valuesB.bound (field_aligned site).2.1 right.2
  have child : ∃ x y shared, LinkedReplay (linkedFamily adx base) a.clipped s shared x ∧
      LinkedReplay (linkedFamily adx base) b.clipped t shared y ∧
      WrapperFieldEffect a site (fieldOperation site) s x ∧ WrapperFieldEffect b site (fieldOperation site) t y ∧ shared.length = fieldCount adx site := by
    by_cases isAdd : site = 9
    · subst site
      simpa [fieldCount] using run_add_pair before.left before.right ctx.imageA ctx.imageB aPos bPos stack point
        aBoundL aBoundR bBoundL bBoundR
    · simpa only [fieldOperation,fieldCount,if_neg isAdd] using
        run_mul_pair before.left before.right ctx.imageA ctx.imageB aPos bPos stack point isAdd aBoundR bBoundR
  obtain ⟨x,y,shared,runA,runB,doneA,doneB,count⟩ := child
  have advance (w : Cpu) (loc : w.rip = base + BitVec.ofNat 64 (callOffset adx (fieldCallSite site)) + 5#64) :
      w.rip = base + BitVec.ofNat 64 next := by
    rw [loc,offset,BitVec.ofNat_add,BitVec.add_assoc]
  refine ⟨x,y,shared,⟨before.left.append runA,before.right.append runB,before.first.after_call aPos doneA,
    before.second.after_call bPos doneB,advance _ doneA.pc,advance _ doneB.pc,?_,?_,by simp [before.count,count]⟩⟩
  · rw [after_field_step]
    exact stored_stage aPos ctx.imageA before.valuesA doneA left.1 left.2
  · rw [after_field_step]
    exact stored_stage bPos ctx.imageB before.valuesB doneB right.1 right.2

#print axioms field_step_pair

end Crypto.BlsG1InSubgroup.X86_64
