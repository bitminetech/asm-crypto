import Proofs.BlsPsi.RISCVCoordinateStage

namespace Crypto.BlsPsi.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations observations_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked sized_phase_public)
open Crypto.BlsFp2Mul.RISCV64 (copyData copyControl copy_parts loopTrace copy_six)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy source target copyLoop)
open Crypto.BlsFp6Mul.RISCV64 (view_register)

theorem copy_observation {s t : CPU} (pc : s.pc = t.pc) (src : source s = source t) (dst : target s = target t) :
    observations copyLoop s = observations copyLoop t := by
  have first := sized_phase_public copy_parts.2.2.2.1 (by decide +kernel) pc (by
    intro r member
    change r ∈ ([29,30] : List Reg) at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact src
    · exact dst)
  have atControl : (runDecoded copyData s).pc = (runDecoded copyData t).pc := by
    rw [linear_run_pc copyData s (by decide +kernel),linear_run_pc copyData t (by decide +kernel),pc]
  have last := sized_phase_public copy_parts.2.2.2.2.1 (by decide +kernel) atControl (by
    intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  rw [copy_parts.1,observations_append,observations_append,first,last]

theorem copy_public {base : Addr} {c d : Invocation base} {s t : CPU}
    (a : CopyLoopRights c s) (b : CopyLoopRights d t)
    (ac : s.reg 7 = 6#64) (bc : t.reg 7 = 6#64)
    (pc : s.pc = t.pc) (src : source s = source t) (dst : target s = target t)
    (n : Nat) (fits : n ≤ 6) : loopTrace s n = loopTrace t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have left := copy_six s ac a.targetValid a.sourceValid (.inr a.disjoint) n (by omega)
    have right := copy_six t bc b.targetValid b.sourceValid (.inr b.disjoint) n (by omega)
    have nextPC : (runCopy s n).pc = (runCopy t n).pc := by rw [left.pc,right.pc,pc]
    have nextSrc : source (runCopy s n) = source (runCopy t n) := by rw [left.src,right.src,src]
    have nextDst : target (runCopy s n) = target (runCopy t n) := by rw [left.dst,right.dst,dst]
    exact congrArg₂ List.append (ih (by omega)) (copy_observation nextPC nextSrc nextDst)

def coordinateTrace (y : Bool) (s : CPU) (neg mul : List (List Access)) : List (List Access) :=
  realCopyTrace y s ++ observations (negPacket y) (copyDone y s) ++ neg ++
    observations (mulPacket y) (negated (negChild y s)) ++ mul

theorem coordinates_same {base : Addr} {c d : Invocation base} {s t u v : CPU} {y : Bool}
    {leftNeg leftMul rightNeg rightMul : List (List Access)}
    (a : ConjugateReady c y s) (b : ConjugateReady d y t) (stack : c.cpu.reg 2 = d.cpu.reg 2)
    (left : CoordinateExecution c y s u leftNeg leftMul) (right : CoordinateExecution d y t v rightNeg rightMul)
    (negA : leftNeg = observations Neg.code (negChild y s))
    (negB : rightNeg = observations Neg.code (negChild y t)) :
    coordinateTrace y s leftNeg leftMul = coordinateTrace y t rightNeg rightMul := by
  have startPC := a.pc.trans b.pc.symm
  have workspace := a.sp.trans ((congrArg (· - 400#64) stack).trans b.sp.symm)
  have ca := copy_arguments y s
  have cb := copy_arguments y t
  have sameCopy : realCopyTrace y s = realCopyTrace y t := by
    have setup := sized_phase_public (by cases y <;> decide +kernel : sizedPhaseChecked 8 [] [] (copyArgs y) = true)
      (by cases y <;> decide +kernel) startPC (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
    have loc : (realReady y s).pc = (realReady y t).pc :=
      ca.pc.trans ((congrArg (· + BitVec.ofNat 64 (if y then 10 else 8)) startPC).trans cb.pc.symm)
    have inp : source (realReady y s) = source (realReady y t) :=
      ca.source.trans ((congrArg (· + coordinateOffset y) workspace).trans cb.source.symm)
    have dst : target (realReady y s) = target (realReady y t) :=
      ca.target.trans ((congrArg (· + 192#64) workspace).trans cb.target.symm)
    exact congrArg₂ List.append setup
      (copy_public (copy_rights y a.sp) (copy_rights y b.sp) ca.count cb.count loc inp dst 6 (by decide))
  let x := left.letEntry
  let z := right.letEntry
  have prepA := copy_six (realReady y s) ca.count (copy_rights y a.sp).targetValid (copy_rights y a.sp).sourceValid
    (.inr (copy_rights y a.sp).disjoint) 6 (by decide)
  have prepB := copy_six (realReady y t) cb.count (copy_rights y b.sp).targetValid (copy_rights y b.sp).sourceValid
    (.inr (copy_rights y b.sp).disjoint) 6 (by decide)
  have copiedPC : (copyDone y s).pc = (copyDone y t).pc := by
    change (runCopy (realReady y s) 6).pc = (runCopy (realReady y t) 6).pc
    rw [prepA.pc,prepB.pc,if_pos rfl,if_pos rfl]
    change (runDecoded (copyArgs y) s).pc + 18#64 = (runDecoded (copyArgs y) t).pc + 18#64
    rw [ca.pc,cb.pc,startPC]
  have noMemory (r : Reg) (h : r ∈ ([] : List Reg)) : (copyDone y s).reg r = (copyDone y t).reg r := by simp at h
  have negSetup := sized_phase_public (by cases y <;> decide +kernel :
    sizedPhaseChecked 400 [] [] (negPacket y) = true) (by cases y <;> decide +kernel) copiedPC noMemory
  have sameNeg : Neg.SamePublic (negChild y s) (negChild y t) := by
    refine ⟨x.coordinates.pc.trans z.coordinates.pc.symm,?_,?_,
      x.coordinates.link.trans z.coordinates.link.symm, x.coordinates.stack.trans
      ((congrArg (· - 400#64) stack).trans z.coordinates.stack.symm)⟩
    · have source : (negInput c.cpu y).base = (negInput d.cpu y).base := by
        cases y
        · exact congrArg (fun v : Addr => v-2048#64+1696#64) stack
        · exact congrArg (fun v : Addr => v-2048#64+1792#64) stack
      exact x.coordinates.source.trans (source.trans z.coordinates.source.symm)
    · exact x.coordinates.target.trans
        ((congrArg (fun v : Addr => v-2048#64+1888#64) stack).trans z.coordinates.target.symm)
  have afterNeg : (negated (negChild y s)).pc = (negated (negChild y t)).pc :=
    (neg_effect x.admitted).ret.trans (sameNeg.link.trans (neg_effect z.admitted).ret.symm)
  have mulSetup := sized_phase_public (by cases y <;> decide +kernel :
    sizedPhaseChecked 400 [] [] (mulPacket y) = true) (by cases y <;> decide +kernel) afterNeg
    (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  obtain ⟨l,lc,lTrace⟩ := left.multiplyCall
  obtain ⟨r,rc,rTrace⟩ := right.multiplyCall
  let g := left.multiplyGeometry
  let k := right.multiplyGeometry
  have pub : Mul.SamePublic l.cpu r.cpu := by
    rw [lc,rc]
    refine ⟨g.pc.trans k.pc.symm,g.sp.trans ((congrArg (· - 400#64) stack).trans k.sp.symm),?_,?_,?_,
      g.link.trans k.link.symm⟩
    · have m := (congrArg Crypto.Baseline.Region.base g.target).trans
        (show (workCoordinate c.cpu y).base = (workCoordinate d.cpu y).base by
          cases y
          · exact congrArg (fun v : Addr => v-2048#64+1648#64) stack
          · exact congrArg (fun v : Addr => v-2048#64+1744#64) stack)
      exact m.trans (congrArg Crypto.Baseline.Region.base k.target).symm
    · exact (congrArg Crypto.Baseline.Region.base g.left).trans (congrArg Crypto.Baseline.Region.base k.left).symm
    · have m := (congrArg Crypto.Baseline.Region.base g.right).trans
        (show (temporary c.cpu).base = (temporary d.cpu).base by
          exact congrArg (fun v : Addr => v-2048#64+1840#64) stack)
      exact m.trans (congrArg Crypto.Baseline.Region.base k.right).symm
  rw [coordinateTrace,coordinateTrace,sameCopy,negSetup,negA,negB,Neg.public_trace sameNeg,mulSetup,lTrace,rTrace,
    Mul.public_trace l r pub]

end Crypto.BlsPsi.RISCV64
