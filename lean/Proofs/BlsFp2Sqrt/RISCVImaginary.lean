import Proofs.BlsFp2Sqrt.RISCVOrient

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFp6Mul (fromFp toFp)
open EthLib.Cryptography.Bls (Fp)

def imaginary (s : CPU) : Fp := inputFp s 1 * (candidate s + candidate s).inverse

structure RootComputed {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base+288#64
  context : Context c s
  pointers : Pointers c s
  memory : BodyMemory c s
  tag : s.reg 19 = normTag c.cpu
  swap : s.reg 8 = mask (swapRoot c.cpu)
  real : workspace c.cpu s 2 = fromFp (candidate c.cpu)
  imag : workspace c.cpu s 3 = fromFp (imaginary c.cpu)

private theorem doubled {base : Addr} {c : Invocation base} {s out : CPU} (atRoot : Oriented c s)
    (step : ScalarUpdated c 9 s out ((scalarLeft c 9 s + scalarRight c 9 s) % BlsFpNeg.modulus)) :
    workspace c.cpu out 1 = fromFp (candidate c.cpu + candidate c.cpu) := by
  have numeric : workspace c.cpu out 1 = (workspace c.cpu s 2 + workspace c.cpu s 2) % BlsFpNeg.modulus :=
    step.result
  rw [numeric, atRoot.root, add_value]

set_option maxRecDepth 18000 in
theorem imaginary_pair {base : Addr} {c d : Invocation base} (pub : SamePublic c d) {s t : CPU}
    (left : Oriented c s) (right : Oriented d t) :
    ∃ x y events, events.length ≤ 508000 ∧ Native c s events x ∧ Native d t events y ∧ RootComputed c x ∧ RootComputed d y := by
  have rootS : scalarLeft c 9 s = fromFp (candidate c.cpu) := left.root
  have rootT : scalarLeft d 9 t = fromFp (candidate d.cpu) := right.root
  have rightS : scalarRight c 9 s = fromFp (candidate c.cpu) := left.root
  have rightT : scalarRight d 9 t = fromFp (candidate d.cpu) := right.root
  obtain ⟨s1,t1,first,na,a,b,v,w⟩ :=
    addition_wrapper pub rfl left.next right.next (reduced rootS) (reduced rightS) (reduced rootT) (reduced rightT)
  have doubleS := doubled left v
  have doubleT := doubled right w
  have nextS : AtCall c 10 s1 := v.next rfl
  have nextT : AtCall d 10 t1 := w.next rfl
  obtain ⟨s2,t2,mid,ni,i,j,invS,invT⟩ := run_inverse pub nextS nextT (reduced doubleS) (reduced doubleT)
  have inverseS : scalarRight c 11 s2 = fromFp ((candidate c.cpu + candidate c.cpu).inverse) := by
    change workspace c.cpu s2 0 = _
    rw [invS.numerical, doubleS, roundtrip]
  have inverseT : scalarRight d 11 t2 = fromFp ((candidate d.cpu + candidate d.cpu).inverse) := by
    change workspace d.cpu t2 0 = _
    rw [invT.numerical, doubleT, roundtrip]
  obtain ⟨x,y,last,m,mS,mT,valS,valT⟩ := multiply_wrapper pub rfl invS.next invT.next (reduced inverseS) (reduced inverseT)
  have finish {k : Invocation base} {before x1 x2 after : CPU}
      (root : Oriented k before) (twice : ScalarUpdated k 9 before x1 ((scalarLeft k 9 before + scalarRight k 9 before) % BlsFpNeg.modulus))
      (inverse : InverseUpdated k x1 x2)
      (product : ScalarUpdated k 11 x2 after (BlsFpMul.referenceValue (scalarLeft k 11 x2) (scalarRight k 11 x2)))
      (inverted : scalarRight k 11 x2 = fromFp ((candidate k.cpu+candidate k.cpu).inverse)) : RootComputed k after := by
    have source : scalarLeft k 11 x2 = fromFp (inputFp k.cpu 1) :=
      input_at (inverse.input (twice.input root.input)) 1
    have value : workspace k.cpu after 3 = _ := product.result
    rw [source,inverted,mul_value] at value
    have retained := (product.slot 2 (by decide)).trans
      ((inverse.saved 2 (by decide)).trans ((twice.slot 2 (by decide)).trans root.root))
    have tag := (product.kept 19 (by decide)).trans
      (inverse.tag.trans ((twice.kept 19 (by decide)).trans root.tag))
    have msk := (product.kept 8 (by decide)).trans
      (inverse.mask.trans ((twice.kept 8 (by decide)).trans root.swap))
    exact ⟨product.pc,product.context,product.pointers,product.input (inverse.input (twice.input root.input)),tag,msk,retained,value⟩
  refine ⟨x,y,_,?_,.append (.append a i) mS,.append (.append b j) mT,
    finish left v invS valS inverseS, finish right w invT valT inverseT⟩
  rw [List.length_append,List.length_append,na,m]
  have simple : (invokeCode 9).length + BlsFpAdd.RISCV64.Standard.fullCode.length +
      ((invokeCode 11).length + BlsFp2Inverse.RISCV64.mulCode.length) ≤ 7000 := by decide +kernel
  omega

end Crypto.BlsFp2Sqrt.RISCV64
