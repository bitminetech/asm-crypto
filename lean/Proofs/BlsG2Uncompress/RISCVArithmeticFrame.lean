import Proofs.BlsG2Uncompress.RISCVParserFixed
import Proofs.BlsG2Uncompress.FieldValues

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


open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read64)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Baseline (BorrowScope)

theorem linked_stable {bytes} (path : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s events t) :
    Stable s t := by
  induction path with
  | nil => exact .refl _
  | @step s t op events fetched grants tail ih =>
    exact Stable.trans ⟨funext (op.permissions s), op.keeps_read s,
      fun p => op.protected_cell s p grants⟩ ih

theorem view_fp2 (scope : BorrowScope) (s : CPU) (p : Addr) :
    BlsFp2Mul.coeffs (view scope s).mem p = readFp2 s.mem p := by
  simp only [view_mem, BlsFp2Mul.coeffs, readFp2, readWords, restricted_read64]

structure ArithmeticFrame (s t : CPU) (scope : BorrowScope) : Prop where
  pc : t.pc = s.reg 1#5
  status : t.reg 10#5 = 0
  anchors : Anchored s t
  fixed : Fixed s t
  stable : Stable s t
  outside : ∀ p, ¬scope.exclusive p → t.mem.cells p = s.mem.cells p

theorem arithmetic_frame {scope : BorrowScope} (stable : Stable s t)
    (pc : t.pc = s.reg 1#5) (status : t.reg 10#5 = 0) (stack : t.reg 2#5 = s.reg 2#5)
    (saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register)
    (fixed : t.reg 3 = s.reg 3 ∧ t.reg 4 = s.reg 4)
    (outside : ∀ p, ¬scope.exclusive p → t.mem.cells p = s.mem.cells p) : ArithmeticFrame s t scope := by
  refine ⟨pc, status, ⟨stack, saved 2, saved 3, saved 4⟩, ?_, stable, outside⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact fixed.1
  · exact fixed.2

#print axioms linked_stable
#print axioms view_fp2
#print axioms arithmetic_frame

end Crypto.BlsG2Uncompress.RISCV64
