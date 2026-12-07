import Proofs.BlsPsi.RISCVMulWindows
import Proofs.BlsG2Affine.RISCVMulChild

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_read8 restricted_read64 restricted_exec
  restricted_scope restrict_reads restrict_writes default_view_read_words view_mem)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.ARM64.Imported (caller_region_contains_offset)

namespace Mul
export Crypto.BlsFp2Mul.RISCV64 (Placed Image inputCoefficients)
end Mul

structure MultiplyValues {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  left : (Mul.inputCoefficients s.mem (Mul.left s).base).canonical
  right : (Mul.inputCoefficients s.mem (Mul.right s).base).canonical

set_option maxRecDepth 16000 in
noncomputable def multiply_inputs {base : Addr} (c : Invocation base) {s : CPU} {y : Bool}
    (g : MulCoordinates c y s) (ctx : Context c s) (values : MultiplyValues c s) :
    Mul.Invocation (Child.mulX.base base) := by
  let sc := Mul.parameters s
  let cpu := view sc s
  let w := mul_windows c y
  have sameScope : Mul.parameters cpu = sc := rfl
  have ri (j : Mul.Image) : Mul.extent cpu j = (Image.multiply j).extent c.cpu base := g.code j
  have ra : Mul.left cpu = multiplierSlice base y := g.left
  have rb : Mul.right cpu = temporary c.cpu := g.right
  have ru : Mul.destination cpu = workCoordinate c.cpu y := g.target
  have rs : Mul.stack cpu = multiplyStack c.cpu := g.stack
  have rt : Mul.constants cpu = mulPool base c.cpu := g.pool
  have addr (j : Mul.Image) : j.addr cpu = (Image.multiply j).address c.cpu base := congrArg Region.base (ri j)
  have textValid (j : Mul.Image) : ((Image.multiply j).extent c.cpu base).Valid :=
    (c.mapped.sail (.multiply j)).window.noWrap
  have operands (p : Addr) (h : (Mul.left cpu).Contains p ∨ (Mul.right cpu).Contains p) : sc.protected p := by
    rw [← sameScope]
    by_cases output : (Mul.destination cpu).Contains p
    · exact .inr (.inl output)
    · exact .inl (.inr (.inr ⟨h,output⟩))
  have placed : Mul.Placed cpu cpu := by
    refine ⟨?_,?_,?_⟩
    · intro j; rw [addr]
      intro i fits
      change UInt8.ofBitVec ((restrictMem sc s.mem).read8 _) = _
      rw [restricted_read8]
      exact ctx.mapped.loaded (.multiply j) i fits
    · intro j; rw [addr]
      exact (restricted_exec (scope := sc) (fun i fits => by
        rw [← sameScope]
        exact .inl (.inl ⟨j,ri j ▸ caller_region_contains_offset _ (textValid j) i fits⟩))).trans
          (ctx.mapped.sail (.multiply j)).executable
    · intro j; rw [addr]; exact (ctx.mapped.grants (.multiply j)).align
  have leftApart (r : Region) (inside : ∀ p, r.Contains p → (frame c.cpu).Contains p) :
      r.Disjoint (multiplierSlice base y) :=
    fun p h => c.separated p (.inr (inside p h.1)) (.inr (.inl (.inl (w.leftIn p h.2))))
  have poolApart (r : Region) (inside : ∀ p, r.Contains p → (frame c.cpu).Contains p) :
      r.Disjoint (mulPool base c.cpu) :=
    fun p h => c.separated p (.inr (inside p h.1)) (.inr (.inl (.inr (.inr (.inl h.2)))))
  have poolSame : ReadSame s.mem c.cpu.mem (mulPool base c.cpu) :=
    fun p h => ctx.constant p (.inr (.inr (.inl h)))
  have poolRead := range_read c.mulPoolWindow.extent c.mulPoolWindow.aligned
    (fun p h => ctx.canRead p (c.readConstants p (.inr (.inr (.inl h)))))
  have stackRead := range_read w.stack w.stackAligned (fun p h => ctx.canRead p (c.readStack p (w.stackIn p h)))
  have stackWrite := range_write w.stack w.stackAligned (fun p h => ctx.canWrite p (c.writeStack p (w.stackIn p h)))
  have leftRead := range_read w.left w.leftAligned
    (fun p h => ctx.canRead p (c.readConstants p (.inl (w.leftIn p h))))
  have rightRead := range_read w.right w.rightAligned (fun p h => ctx.canRead p (c.readStack p (w.rightIn p h)))
  have resultWrite := range_write w.target w.targetAligned
    (fun p h => ctx.canWrite p (c.writeStack p (w.targetIn p h)))
  refine {
    cpu := cpu, pc := g.pc, placed := placed, grants := ?_, authority := sameScope.symm ▸ restricted_scope sc s.mem
    codeValid := fun j => (ri j).symm ▸ textValid j
    constantValid := rt.symm ▸ c.mulPoolWindow.extent
    leftValid := ra.symm ▸ w.left, rightValid := rb.symm ▸ w.right, resultValid := ru.symm ▸ w.target
    stackValid := rs.symm ▸ w.stack
    stackSepCode := ?_, resultSepCode := ?_
    stackSepPool := by rw [rs,rt]; exact poolApart _ w.stackIn
    stackSepLeft := by rw [rs,ra]; exact leftApart _ w.stackIn
    stackSepRight := by rw [rs,rb]; exact w.stackRight
    stackSepResult := by rw [rs,ru]; exact w.stackTarget
    resultSepPool := by rw [ru,rt]; exact poolApart _ w.targetIn
    leftAlias := .inr (by rw [ru,ra]; exact leftApart _ w.targetIn)
    rightAlias := .inr (by rw [ru,rb]; exact w.targetRight)
    leftCanonical := ?_, rightCanonical := ?_, alignedReturn := ?_
    alignedStack := (congrArg (fun addr : Addr => addr.toNat % 16) g.sp).trans w.spAligned
    alignedResult := (congrArg (fun r : Region => r.base.toNat % 8) ru).trans w.targetAligned
    alignedLeft := (congrArg (fun r : Region => r.base.toNat % 8) ra).trans w.leftAligned
    alignedRight := (congrArg (fun r : Region => r.base.toNat % 8) rb).trans w.rightAligned
    modulusValue := ?_, negInverseValue := ?_
  }
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact restrict_reads (ra.symm ▸ w.left) (ra.symm ▸ leftRead) (fun p h => operands p (.inl h))
    · exact restrict_reads (rb.symm ▸ w.right) (rb.symm ▸ rightRead) (fun p h => operands p (.inr h))
    · exact restrict_reads (rt.symm ▸ c.mulPoolWindow.extent) (rt.symm ▸ poolRead) (fun p h =>
        sameScope ▸ (show (Mul.parameters cpu).protected p from .inl (.inr (.inl h))))
    · exact restrict_writes (ru.symm ▸ w.target) (ru.symm ▸ resultWrite) (fun p h =>
        sameScope ▸ (show (Mul.parameters cpu).exclusive p from .inl h))
    · exact restrict_reads (rs.symm ▸ w.stack) (rs.symm ▸ stackRead) (fun p h =>
        sameScope ▸ (show (Mul.parameters cpu).protected p from .inr (.inr h)))
    · exact restrict_writes (rs.symm ▸ w.stack) (rs.symm ▸ stackWrite) (fun p h =>
        sameScope ▸ (show (Mul.parameters cpu).exclusive p from .inr h))
  · intro j; rw [rs,ri]
    exact fun p h => c.separated p (.inr (w.stackIn p h.1)) (.inl ⟨.multiply j,h.2⟩)
  · intro j; rw [ru,ri]
    exact fun p h => c.separated p (.inr (w.targetIn p h.1)) (.inl ⟨.multiply j,h.2⟩)
  · change (Mul.inputCoefficients (restrictMem sc s.mem) (Mul.left s).base).canonical
    simp only [Mul.inputCoefficients, Crypto.BlsFpSub.RISCV64.readLimbs, restricted_read64]

    exact values.left
  · change (Mul.inputCoefficients (restrictMem sc s.mem) (Mul.right s).base).canonical
    simp only [Mul.inputCoefficients, Crypto.BlsFpSub.RISCV64.readLimbs, restricted_read64]

    exact values.right
  · change (s.reg 1).toNat % 2 = 0
    rw [g.link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have even : base.toNat % 2 = 0 := (c.mapped.grants .wrapper).align
    cases y
    · change (base.toNat+124) % 2 = 0
      omega
    · change (base.toNat+172) % 2 = 0
      omega
  · rw [rt]
    change BlsFpNeg.ARM64.readWords (restrictMem sc s.mem) (mulPool base c.cpu).base = _
    rw [default_view_read_words]
    exact (poolSame.limbs c.mulPoolWindow.extent (by change 48 ≤ 56; decide)).trans c.mulModulus
  · rw [rt,view_mem,restricted_read64]
    exact (poolSame.word c.mulPoolWindow.extent 48 (by change 48+8 ≤ 56; decide)).trans c.mulInverse

end Crypto.BlsPsi.RISCV64
