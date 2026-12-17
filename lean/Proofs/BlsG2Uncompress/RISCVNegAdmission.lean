import Proofs.BlsG2Uncompress.RISCVNegCall
import Proofs.BlsG2Uncompress.RISCVSquareLink

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.BlsFp2NegStandard.RISCV64
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)

structure NegPlacement (s : CPU) : Prop where
  placed : Placed s s
  perms : Permissions s s
  even : s.pc.toNat % 2 = 0
  linked : (s.reg 1#5).toNat % 2 = 0
  dstValid : (destination s).Valid
  leftValid : (left s).Valid
  tableValid : (constants s).Valid
  stackValid : (stack s).Valid
  stackLeft : (stack s).Disjoint (left s)
  stackOutput : (stack s).Disjoint (destination s)
  stackPool : (stack s).Disjoint (constants s)
  dstPool : (destination s).Disjoint (constants s)
  disjointInput : (destination s).Disjoint (left s)
  modulus : readLimbs s.mem (constants s).base = modulusWords
  frozen : ∀ i < 48, let p := s.mem.perm ((constants s).base + BitVec.ofNat 64 i)
    (p.w && !p.x) = false

theorem NegPlacement.advance (h : NegPlacement s) (stable : Stable s t) (same : SamePublic t s) :
    NegPlacement t := by
  have addr (r : Image) : r.addr t = r.addr s := by cases r <;> simp only [Image.addr, calleeAddr, same.pc]
  have src : left t = left s := by rw [left, left, same.left]
  have dst : destination t = destination s := by rw [destination, destination, same.output]
  have pool : constants t = constants s := by simp only [constants, calleeAddr, same.pc]
  have stk : stack t = stack s := by simp only [stack, Crypto.Poly1305.RISCV64.savedBase, same.sp]
  refine {
    even := by rw [same.pc]; exact h.even
    linked := by rw [same.link]; exact h.linked
    dstValid := by rw [dst]; exact h.dstValid
    leftValid := by rw [src]; exact h.leftValid
    tableValid := by rw [pool]; exact h.tableValid
    stackValid := by rw [stk]; exact h.stackValid
    stackLeft := by rw [stk, src]; exact h.stackLeft
    stackOutput := by rw [stk, dst]; exact h.stackOutput
    stackPool := by rw [stk, pool]; exact h.stackPool
    dstPool := by rw [dst, pool]; exact h.dstPool
    disjointInput := by rw [dst, src]; exact h.disjointInput
    modulus := by rw [pool, ← h.modulus]; exact stable.readonly_limbs _ h.frozen
    frozen := by rw [pool, stable.permissions]; exact h.frozen
    placed := ?_, perms := ?_ }
  · constructor
    · intro r
      rw [addr]
      exact (stable.keeps_executable_image (bytes := r.bytes) (imageBase := r.addr s)
        (h.placed.image r) (h.placed.exec r)).1
    · intro r
      rw [addr]
      exact stable.keeps_exec _ _ (h.placed.exec r)
    · intro r
      rw [addr]
      exact h.placed.even r
  · have step := stable.keeps_access
    constructor
    · rw [src]; exact fun off al ok => step _ (h.perms.left off al ok)
    · rw [pool]; exact fun off al ok => step _ (h.perms.table off al ok)
    · rw [dst]; exact fun off al ok => step _ (h.perms.result off al ok)
    · rw [stk]; exact fun off al ok => step _ (h.perms.stackRead off al ok)
    · rw [stk]; exact fun off al ok => step _ (h.perms.stackWrite off al ok)

theorem NegPlacement.resources (h : NegPlacement s) (stable : Stable s t) (same : SamePublic t s)
    (valid : (readFp2 t.mem (t.reg 10#5)).canonical) :
    Boundary t ∧ Placed t t ∧ Permissions t t := by
  have a := h.advance stable same
  exact ⟨{
    even := a.even
    linked := a.linked
    dstValid := a.dstValid
    leftValid := a.leftValid
    tableValid := a.tableValid
    stackValid := a.stackValid
    stackLeft := a.stackLeft
    stackOutput := a.stackOutput
    stackPool := a.stackPool
    dstPool := a.dstPool
    disjointInput := a.disjointInput
    modulus := a.modulus
    canonicalLeft := valid }, a.placed, a.perms⟩

def negEntry (base : Addr) (s : CPU) := entered .negate base s

theorem neg_same (base : Addr) (sp : s.reg 2#5 = t.reg 2#5) (dest : s.reg 18#5 = t.reg 18#5) :
    SamePublic (negEntry base s) (negEntry base t) := by
  have f := entered_effect .negate base s
  have g := entered_effect .negate base t
  exact ⟨f.pc.trans g.pc.symm, f.stack.trans (sp.trans g.stack.symm), f.resume.trans g.resume.symm,
    f.second.trans ((congrArg (· + 96#64) dest).trans g.second.symm),
    f.first.trans ((congrArg (· + 96#64) sp).trans g.first.symm)⟩

#print axioms NegPlacement.advance
#print axioms NegPlacement.resources
#print axioms neg_same

end Crypto.BlsG2Uncompress.RISCV64
