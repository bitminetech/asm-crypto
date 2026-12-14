import Proofs.BlsG1AddAffine.RISCVSerial
import Proofs.BlsG1AddAffine.RISCVLocalTrace

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.BlsG1Double (pointValue)
open Crypto.AES128CTR.RISCV64 (observations Op)
open Crypto.BlsG1Add.RISCV64.Public (public_final_fetch publicPath)
open Crypto.Poly1305.RISCV64 (PublicFlow scalar)

private theorem raw_public {s t : CPU} (same : SamePublic s t) :
    pointValue s.mem (layout s).first = pointValue t.mem (layout t).first := by
  rw [BlsG1Double.point_value,BlsG1Double.point_value,same.firstValue]

private theorem infinity_public {s t : CPU} (same : SamePublic s t) :
    infinityCheck s = infinityCheck t :=
  congrArg (fun p : Nat × Nat × Nat => p.2.2 == 0) (raw_public same)

private theorem projection_public {s t : CPU} (same : SamePublic s t) (y : Bool) :
    projectionCheck s y = projectionCheck t y := by
  have projected : projectionValues (layout s) s.mem = projectionValues (layout t) t.mem := by
    unfold projectionValues
    rw [same.firstValue,same.secondValue]
  cases y
  · have x := congrArg Prod.fst (raw_public same)
    change BlsFp2Mul.fieldValue s.mem (layout s).first =
      BlsFp2Mul.fieldValue t.mem (layout t).first at x
    unfold projectionCheck inputValue inputSlot
    simp [inputRegion,source,BlsFp12Conjugate.slice,BitVec.add_zero,x,projected]
  · have y := congrArg (fun p : Nat × Nat × Nat => p.2.1) (raw_public same)
    change (BlsFp2Mul.fieldValue s.mem ((layout s).first+48#64) ==
        (projectionValues (layout s) s.mem).2) =
      (BlsFp2Mul.fieldValue t.mem ((layout t).first+48#64) ==
        (projectionValues (layout t) t.mem).2)
    change BlsFp2Mul.fieldValue s.mem ((layout s).first+48#64) =
      BlsFp2Mul.fieldValue t.mem ((layout t).first+48#64) at y
    rw [y,projected]

private theorem test_at {base : Addr} {a b : Invocation base} {s t : CPU} (same : SamePublic a.cpu b.cpu)
    (test : Test) (l : AtWrapper a.cpu s test.offset) (r : AtWrapper b.cpu t test.offset) :
    test.trace s = test.trace t :=
  test_public test (l.pc.trans ((congrArg (·+BitVec.ofNat 64 test.offset) same.pc).trans r.pc.symm))
    (l.first.trans ((congrArg Layout.first same.layout).trans r.first.symm))
    (l.stack.trans ((congrArg Layout.work same.layout).trans r.stack.symm))

private theorem jump_public {s t : CPU} (site : Nat) (pc : s.pc = t.pc) :
    observations (aesOps [jumpExit site]) s = observations (aesOps [jumpExit site]) t := by
  change [[Access.fetch s.pc 2]] = [[Access.fetch t.pc 2]]
  rw [pc]

private theorem affine_public {base : Addr} {a b : Invocation base} {s t : CPU} {left right : List (List Access)}
    (same : SamePublic a.cpu b.cpu) (l : AtWrapper a.cpu s 0x5a) (r : AtWrapper b.cpu t 0x5a)
    (one : AffineTrace a s left) (two : AffineTrace b t right) : left = right := by
  obtain ⟨xyL,zL,rfl⟩ := one.fragments
  obtain ⟨xyR,zR,rfl⟩ := two.fragments
  have dest := congrArg Layout.destination same.layout
  have leftDst := l.output.trans (dest.trans r.output.symm)
  have rightSrc := l.second.trans ((congrArg Layout.second same.layout).trans r.second.symm)
  have head := copy_public .affineXY (l.pc.trans ((congrArg (·+BitVec.ofNat 64 0x5a) same.pc).trans r.pc.symm))
    leftDst (fun _ => rightSrc)
  have mid := copy_public .affineZ
    (xyL.pc.trans ((congrArg (·+BitVec.ofNat 64 (CopySite.affineXY.loop+18)) same.pc).trans xyR.pc.symm))
    (xyL.dest.trans (dest.trans xyR.dest.symm)) (by intro impossible; cases impossible)
  have finish := jump_public 0x96
    (zL.pc.trans ((congrArg (·+BitVec.ofNat 64 (CopySite.affineZ.loop+18)) same.pc).trans zR.pc.symm))
  rw [head,mid,finish]

private theorem inverse_public {base : Addr} {a b : Invocation base} {s t : CPU} {left right : List (List Access)}
    (same : SamePublic a.cpu b.cpu) (l : AtWrapper a.cpu s 0x124) (r : AtWrapper b.cpu t 0x124)
    (one : InverseTrace a s left) (two : InverseTrace b t right) : left = right := by
  obtain ⟨xL,yL,zL,rfl⟩ := one.fragments
  obtain ⟨xR,yR,zR,rfl⟩ := two.fragments
  have dest := congrArg Layout.destination same.layout
  have head := copy_public .inverseX
    (l.pc.trans ((congrArg (·+BitVec.ofNat 64 0x124) same.pc).trans r.pc.symm))
    (l.output.trans (dest.trans r.output.symm)) (by intro impossible; cases impossible)
  have second := copy_public .inverseY
    (xL.pc.trans ((congrArg (·+BitVec.ofNat 64 (CopySite.inverseX.loop+18)) same.pc).trans xR.pc.symm))
    (xL.dest.trans (dest.trans xR.dest.symm)) (by intro impossible; cases impossible)
  have zero := zero_public
    (yL.pc.trans ((congrArg (·+BitVec.ofNat 64 (CopySite.inverseY.loop+18)) same.pc).trans yR.pc.symm))
    (yL.dest.trans (dest.trans yR.dest.symm))
  rw [head,second,zero,jump_public 0x17c
    (zL.pc.trans ((congrArg (·+0x17c#64) same.pc).trans zR.pc.symm))]

private theorem double_public {base : Addr} {a b : Invocation base} {s t : CPU} {left right : List (List Access)}
    (same : SamePublic a.cpu b.cpu) (p : AtWrapper a.cpu s 0x11a) (q : AtWrapper b.cpu t 0x11a)
    (one : DoubleTrace a s left) (two : DoubleTrace b t right) : left = right := by
  obtain ⟨childL,outL,restrictedL,callL,arrivalL,returnL,sameL,transcriptL,rfl⟩ := one.fragments
  obtain ⟨childR,outR,restrictedR,callR,arrivalR,returnR,sameR,transcriptR,rfl⟩ := two.fragments
  have pc := p.pc.trans ((congrArg (·+BitVec.ofNat 64 0x11a) same.pc).trans q.pc.symm)
  have forward : Image.double.addr a.cpu = Image.double.addr b.cpu := by simp [Image.addr,same.pc]
  have head := access_free_public (ops := doubleCode) (by decide +kernel) (by decide +kernel) pc
  have nested : BlsG1Double.Standard.RISCV64.SamePublic callL.cpu callR.cpu := by
    rw [sameL,sameR]
    exact ⟨arrivalL.pc.trans (forward.trans arrivalR.pc.symm),
      arrivalL.stack.trans ((congrArg Layout.work same.layout).trans arrivalR.stack.symm),
      arrivalL.src.trans ((congrArg Layout.first same.layout).trans arrivalR.src.symm),
      arrivalL.dst.trans ((congrArg Layout.destination same.layout).trans arrivalR.dst.symm),
      arrivalL.link.trans ((congrArg (·+290#64) same.pc).trans arrivalR.link.symm)⟩
  rw [head,same_double_trace forward callL callR nested transcriptL transcriptR,
    jump_public 0x122 (returnL.pc.trans ((congrArg (·+290#64) same.pc).trans returnR.pc.symm))]

private theorem after_x_public {base : Addr} {a b : Invocation base} {s t : CPU} {e f : List (List Access)}
    (same : SamePublic a.cpu b.cpu) (one : AfterX a s e) (two : AfterX b t f) : e = f := by
  have x := projection_public same false
  have y := projection_public same true
  cases one <;> cases two
  case generic.generic _ _ testL workL readyL doneL _ _ testR workR readyR doneR =>
    have pc := readyL.pc.trans ((congrArg (·+BitVec.ofNat 64 0x256) same.pc).trans readyR.pc.symm)
    have sp := readyL.stack.trans ((congrArg Layout.work same.layout).trans readyR.stack.symm)
    have dest := readyL.output.trans ((congrArg Layout.destination same.layout).trans readyR.output.symm)
    rw [stages_public same workL workR,result_copy_public pc sp dest]
  case doubles.doubles _ xL yL preL readyL doL _ xR yR preR readyR doR =>
    rw [test_at same .y preL preR,double_public same readyL readyR doL doR]
  case inverse.inverse _ xL yL preL readyL doL _ xR yR preR readyR doR =>
    rw [test_at same .y preL preR,inverse_public same readyL readyR doL doR]
  all_goals exfalso; simp_all

private theorem tail_public {base : Addr} {a b : Invocation base} {s t : CPU} {e f : List (List Access)}
    (same : SamePublic a.cpu b.cpu) (one : BodyTail a s e) (two : BodyTail b t f) : e = f := by
  have zero := infinity_public same
  cases one <;> cases two
  case affine.affine testL readyL emitL testR readyR emitR =>
    exact affine_public same readyL readyR emitL emitR
  case finite.finite _ _ _ testL calcL readyL emitL _ _ _ testR calcR readyR emitR =>
    rw [stages_public same calcL calcR,test_at same .x readyL readyR,after_x_public same emitL emitR]
  all_goals exfalso; simp_all

private theorem release_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations (aesOps release) s = observations (aesOps release) t := by
  let front := (aesOps release).dropLast
  let last : Op := .core (scalar .ret 2)
  have same : PublicFlow [2#5] s t := by
    refine ⟨pc,?_⟩
    intro q known
    obtain rfl := List.mem_singleton.mp known
    exact sp
  exact public_final_fetch (ops := front) (last := last) (by decide +kernel) same (fun _ => rfl)

theorem transcript_public {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {left right : List (List Access)} (one : Transcript a left) (two : Transcript b right) : left = right := by
  obtain ⟨beforeA,headA,bodyA,pcA,spA,rfl⟩ := one.fragments
  obtain ⟨beforeB,headB,bodyB,pcB,spB,rfl⟩ := two.fragments
  obtain ⟨tailA,atA,shapeA,rfl⟩ := bodyA.fragments
  obtain ⟨tailB,atB,shapeB,rfl⟩ := bodyB.fragments
  rw [capture_public same,test_at same .infinity atA atB,
    tail_public same shapeA shapeB,
    release_public (pcA.trans ((congrArg (·+0x270#64) same.pc).trans pcB.symm))
      (spA.trans ((congrArg Layout.work same.layout).trans spB.symm))]

end Crypto.BlsG1AddAffine.RISCV64
