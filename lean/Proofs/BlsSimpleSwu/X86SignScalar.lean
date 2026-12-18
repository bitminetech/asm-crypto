import Proofs.BlsSimpleSwu.X86SignData

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp2Sgn0.X86_64 hiding Path SamePublic
open Crypto.BlsG2Uncompress.X86_64 (CallArgs Preserved Frozen native_limbs)
open Crypto.BlsFp6Mul.X86_64 (restrict restricted)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

namespace ScalarSign

structure Room (base : Val) (outer : Authority) (cpu : Cpu) : Prop where
  images : ∀ r : Crypto.BlsFp2Sgn0.X86_64.Image, loaded r.bytes (r.address base) cpu
  imageValid : ∀ r : Crypto.BlsFp2Sgn0.X86_64.Image, (imageRegion base r).Valid
  stackValid : (wideStack cpu).Valid
  inputValid : (inputRegion cpu).Valid
  outputValid : (outputRegion cpu).Valid
  constantsValid : (constantPool base).Valid
  stackAlign : (stack cpu).toNat % 16 = 8
  inputAlign : (inputRegion cpu).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  constantAlign : (constantPool base).base.toNat % 8 = 0
  stackInput : (wideStack cpu).Disjoint (inputRegion cpu)
  stackOutput : (wideStack cpu).Disjoint (outputRegion cpu)
  stackConstants : (wideStack cpu).Disjoint (constantPool base)
  stackImages : ∀ r, (wideStack cpu).Disjoint (imageRegion base r)
  outputImages : ∀ r, (outputRegion cpu).Disjoint (imageRegion base r)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  outputConstants : (outputRegion cpu).Disjoint (constantPool base)
  imageRights : ∀ r p, (imageRegion base r).Contains p → canonical p = true ∧ (restrict outer (scope base cpu)).executable p
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ (restrict outer (scope base cpu)).readable p
  readConstants : ∀ p, (constantPool base).Contains p → canonical p = true ∧ (restrict outer (scope base cpu)).readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ (restrict outer (scope base cpu)).readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ (restrict outer (scope base cpu)).writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ (restrict outer (scope base cpu)).writable p
  modulusImage : Crypto.BlsFpMul.X86_64.StandardCall.modulusWords cpu
    (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (canonicalBase base)) = modulusWords
  inverseImage : Crypto.BlsFpMul.X86_64.StandardCall.constantWord cpu
    (Crypto.BlsFpCanonical.X86_64.StandardCall.multiplyBase (canonicalBase base)) 48 =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  fixedCode : ∀ i, Frozen outer (imageRegion base i)
  fixedPool : Frozen outer (constantPool base)

theorem Room.enter (h : Room base ra a) (args : CallArgs a t) (pc : t.rip = base)
    (live : t.ms = none) (st : Preserved ra a t)
    (link : X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true)
    (wx : ∀ p, ra.executable p → ¬ra.writable p)
    (ok : (readFp2 (byteView t.mem) (t.regs.get .rdi)).canonical) :
    ∃ c : Invocation base, c.authority = restrict ra (scope base t) ∧ c.cpu = t := by
  have sp : stack t = stack a := args.sp
  have stk : wideStack t = wideStack a := by rw [wideStack,wideStack,sp]
  have own : ownedStack t = ownedStack a := by rw [ownedStack,ownedStack,stk]
  have lnk : linkRegion t = linkRegion a := by rw [linkRegion,linkRegion,stk]
  have inp : inputRegion t = inputRegion a := by rw [inputRegion,inputRegion,args.first]
  have out : outputRegion t = outputRegion a := by rw [outputRegion,outputRegion,args.second]
  have sc : scope base t = scope base a := by rw [scope,scope,lnk,inp,own,out]
  refine ⟨{
    cpu := t
    authority := restrict ra (scope base t)
    pc := pc
    live := live
    returnCanonical := link
    permissions := restricted _ _
    codeReadOnly := fun p e w => wx p e.1 w.1
    lowCanonical := by
      change (readLimbs t.mem (t.regs.get .rdi + 0#64)).value < _
      rw [BitVec.add_zero,native_limbs]; exact ok.1
    highCanonical := by
      change (readLimbs t.mem (t.regs.get .rdi + 48#64)).value < _
      rw [native_limbs]; exact ok.2
    images := fun i => st.code (h.imageValid i) (h.fixedCode i) (h.images i)
    imageValid := h.imageValid
    stackValid := by simp only [stk]; exact h.stackValid
    inputValid := by simp only [inp]; exact h.inputValid
    outputValid := by simp only [out]; exact h.outputValid
    constantsValid := h.constantsValid
    stackAlign := by simp only [sp]; exact h.stackAlign
    inputAlign := by simp only [inp]; exact h.inputAlign
    outputAlign := by simp only [out]; exact h.outputAlign
    constantAlign := h.constantAlign
    stackInput := by simp only [stk, inp]; exact h.stackInput
    stackOutput := by simp only [stk, out]; exact h.stackOutput
    stackConstants := by simp only [stk]; exact h.stackConstants
    stackImages := by simp only [stk]; exact h.stackImages
    outputImages := by simp only [out]; exact h.outputImages
    outputInput := by simp only [inp, out]; exact h.outputInput
    outputConstants := by simp only [out]; exact h.outputConstants
    imageRights := by simp only [sc]; exact h.imageRights
    readInput := by simp only [inp, sc]; exact h.readInput
    readConstants := by simp only [sc]; exact h.readConstants
    readStack := by simp only [stk, sc]; exact h.readStack
    writeStack := by simp only [own, sc]; exact h.writeStack
    writeOutput := by simp only [out, sc]; exact h.writeOutput
    modulusImage := (st.limbs _ h.constantsValid h.fixedPool (by decide : 48 ≤ 56)).trans h.modulusImage
    inverseImage := by
      have word := st.word _ h.constantsValid h.fixedPool 48 (Nat.le_refl 56)
      rw [← h.inverseImage]
      unfold Crypto.BlsFpMul.X86_64.StandardCall.constantWord
      rw [BitVec.ofNat_add,← BitVec.add_assoc]
      exact word }, rfl, rfl⟩

theorem lift_call {addr : Val} (c : Invocation addr)
    (auth : c.authority = restrict ra (scope addr c.cpu))
    (pc : addr = CallSite.signU.target false base)
    (run : LinkedReplay (family addr) c.authority c.cpu ev t) (result : TailResult c t) :
    SignCall false base ra c.cpu ev t := by
  subst addr
  rw [auth] at run
  refine ⟨.linked (.sign rfl) (clipped_replay run),⟨result.link,result.sp,result.live,result.saved⟩,?_,?_⟩
  · have eq := result.word
    simp only [coefficient,inputRegion,regionSlice,if_true,Bool.false_eq_true,if_false,
      BitVec.add_zero,native_limbs] at eq
    rw [sign, ← show (readFp2 (byteView c.cpu.mem) (c.cpu.regs.get .rdi)).bytes =
        element (readFp2 (byteView c.cpu.mem) (c.cpu.regs.get .rdi)).values from
        BlsG2Uncompress.bytes_of_values rfl]
    exact eq
  · intro p spill dst
    apply run.keeps_unwritable p
    rintro ⟨_,hit|hit⟩
    · apply spill
      simpa only [ownedStack,regionSlice,wideStack,stack,BitVec.add_zero] using hit
    · exact dst hit

theorem both {y : Bool} (ga : Gate false base ra a) (gb : Gate false base rb b)
    (same : SamePublic a b)
    (left : Room (CallSite.signU.target false base) ra (slots false base (signSite y) a))
    (right : Room (CallSite.signU.target false base) rb (slots false base (signSite y) b))
    (ha : SignReady base a s y) (hb : SignReady base b t y) :
    ∃ events outA outB, events.length ≤ 4 + stepBound ∧
      Path false base ra s events outA ∧ Path false base rb t events outB ∧
      Signed base a s outA y ∧ Signed base b t outB y := by
  obtain ⟨front,u,v,len,h,k⟩ := paired_invoke ha.toLocalState hb.toLocalState ga gb same
  obtain ⟨c,eqA,rfl⟩ := left.enter h.child.args h.child.sign_pc h.child.step.live h.kept h.link ga.code.separate
    (by change BlsFp6Mul.reduced (readFp2 _ _).values; rw [h.child.sign_value ga.geometry]; exact ha.canonical)
  obtain ⟨d,eqB,rfl⟩ := right.enter k.child.args k.child.sign_pc k.child.step.live k.kept k.link gb.code.separate
    (by change BlsFp6Mul.reduced (readFp2 _ _).values; rw [k.child.sign_value gb.geometry]; exact hb.canonical)
  have pub : Crypto.BlsFp2Sgn0.X86_64.SamePublic c d := by
    refine ⟨?_,?_,?_,h.child.step.link.trans k.child.step.link.symm⟩
    · rw [stack,stack,h.child.stack,k.child.stack,same.work]
    · simp only [inputRegion,h.child.sign_src,k.child.sign_src,same.layout_eq]
    · simp only [outputRegion,h.child.sign_dst,k.child.sign_dst,signArea,same.layout_eq]
  obtain ⟨_,_,_,_,l⟩ := native_path c
  obtain ⟨_,_,_,_,r⟩ := native_path d
  obtain ⟨pa,sa⟩ := sign_done ga.geometry ha h (lift_call c eqA rfl l.replay l.result)
  obtain ⟨pb,sb⟩ := sign_done gb.geometry hb k (lift_call d eqB rfl r.replay r.result)
  rw [← public_trace pub l r] at pb
  refine ⟨_,_,_,?_,pa,pb,sa,sb⟩
  rw [List.length_append]
  exact Nat.add_le_add len l.length_le

end ScalarSign

#print axioms ScalarSign.Room.enter
#print axioms ScalarSign.lift_call
#print axioms ScalarSign.both

end Crypto.BlsSimpleSwu.X86_64
