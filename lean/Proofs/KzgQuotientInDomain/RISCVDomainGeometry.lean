import Proofs.KzgQuotientInDomain.RISCVDispatch
import Proofs.KzgQuotientInDomain.RISCVDomainSerial
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)

open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.RISCV64 (call_effect)

variable {c d : Context} {s t u v : CPU}

open Crypto.Kzg.Domain.Qualified.RISCV64 (frame table scope fixedRegion constants)
open Crypto.HMACSHA256 (stackRegion regionSlice)

def Context.imageCell (c : Context) := fixedRegion c.domain c.entry
theorem constants_eq (c : Context) (s : CPU) : constants c.domain s = constants c.domain c.entry := by
  simp only [constants,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.constants,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.orderArea,Crypto.Kzg.Domain.Qualified.RISCV64.rootsReferenceCpu,Crypto.RISCV64.reg_put]
  rfl
theorem fixed_eq (c : Context) (s : CPU) : fixedRegion c.domain s = c.imageCell := by
  unfold Context.imageCell fixedRegion
  rw [constants_eq]

theorem Dispatched.table_eq (h : Dispatched c s) : table s = c.req.roots := by
  unfold table
  rw [h.first]
  simp only [Request.roots,Request.scratch,regionSlice,RootsOfUnity.outputRegion,BitVec.add_zero]

theorem Dispatched.frame_eq (h : Dispatched c s) : frame s = c.frame.part 0 592 := by
  unfold frame
  rw [h.stack]
  exact (Stack.callee_eq c.frame).symm

theorem Dispatched.frame_in (h : Dispatched c s) :
    ∀ p, (frame s).Contains p → c.frame.area.Contains p := by
  rw [h.frame_eq]
  exact h.active.ready.layout.good.inside 0 592 (by change 0 + 592 ≤ 768;decide)

theorem Dispatched.frame_child (h : Dispatched c s) :
    ∀ p, (frame s).Contains p → c.frame.callee.Contains p := by
  rw [h.frame_eq]
  exact h.active.ready.layout.good.subset 0 592 0 592 (by decide) (by decide)
    (by change 0 + 592 ≤ 768;decide)

theorem Dispatched.table_in (h : Dispatched c s) :
    ∀ p, (table s).Contains p → c.req.writable p := by
  rw [h.table_eq]
  exact fun p hp => .inl (h.active.ready.layout.valid.rootPart p hp)

theorem Dispatched.apart (h : Dispatched c s) : (frame s).Disjoint (table s) :=
  fun p hit => h.active.ready.layout.apart p (.inr (h.table_in p hit.2)) (h.frame_in p hit.1)

theorem Dispatched.space (h : Dispatched c s) :
    592 ≤ (s.reg 2#5).toNat ∧ (s.reg 2#5).toNat % 16 = 0 := by
  rw [h.stack]
  have space := h.active.ready.layout.good.room
  have align := h.active.ready.layout.stack
  change 768 ≤ (c.entry.reg 2#5).toNat at space
  simp only [Context.frame,layoutAt,Stack.low,BitVec.toNat_sub,BitVec.toNat_ofNat] at align ⊢
  omega

end Crypto.Kzg.QuotientInDomain.RISCV64
