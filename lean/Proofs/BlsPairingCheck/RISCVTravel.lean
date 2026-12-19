import Proofs.BlsPairingCheck.RISCVAffineTable

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}

structure Travel (start : Crypto.RISCV64.CPU) (l : Layout) (s : Crypto.RISCV64.CPU) : Prop where
  kept : Keeps l (stack start).full (memory start) (memory s)
  reads : ∀ p, start.mem.canRead p 1 = true → s.mem.canRead p 1 = true

theorem Travel.advance (v : Travel start l s) (path : Path start sc s es t)
    (h : Keeps l (stack start).full (memory s) (memory t)) : Travel start l t :=
  ⟨v.kept.trans h,fun p r => path.read p (v.reads p r)⟩

theorem Launched.travel (a : Launched start sc l i n k site s) (v : Travel start l s) :
    Travel start l (site.child start.pc s) :=
  v.advance a.path a.impact.keeps

structure AffineData (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) : Prop where
  ram : RAM l (stack start)
  cover : ∀ p, borrowed l (stack start).full p → sc.protected p
  g1 : ∀ s : Crypto.RISCV64.CPU, s.pc = (g1Base start.pc) → G1Table start s sc l
  g1Read : ∀ s : CPU, s.pc = (g1Base start.pc) → ∀ p, BlsG1Affine.RISCV64.constants s p → start.mem.canRead p 1 = true
  g2 : ∀ s : Crypto.RISCV64.CPU, s.pc = (g2Base start.pc) → G2Table start s sc l
  g2Read : ∀ s : CPU, s.pc = (g2Base start.pc) → ∀ p, BlsG2Affine.RISCV64.constants s p → start.mem.canRead p 1 = true

theorem ChildEntry.g1_invocation (h : ChildEntry start sc l i k .g1 s)
    (data : AffineData start sc l) (v : Travel start l s)
    (hi : i < l.count) (hk : k < 4) (valid : (readPair (memory s) (l.current i)).Valid) :
    ∃ c : BlsG1Affine.RISCV64.Invocation (g1Base start.pc), c.cpu = s ∧ c.ambient = sc := by
  exact h.g1_call hi hk valid (data.g1 s h.target) v.kept data.ram data.cover
    (fun p hit => v.reads p (data.g1Read s h.target p hit))

theorem ChildEntry.g2_invocation (h : ChildEntry start sc l i k .g2 s)
    (data : AffineData start sc l) (v : Travel start l s)
    (hi : i < l.count) (hk : k < 4) (valid : (readPair (memory s) (l.current i)).Valid) :
    ∃ c : BlsG2Affine.RISCV64.Invocation (g2Base start.pc), c.cpu = s ∧ c.ambient = sc := by
  exact h.g2_call hi hk valid (data.g2 s h.target) v.kept data.ram data.cover
    (fun p hit => v.reads p (data.g2Read s h.target p hit))

#print axioms Travel.advance
#print axioms Launched.travel
#print axioms ChildEntry.g1_invocation
#print axioms ChildEntry.g2_invocation

end Crypto.BlsPairingCheck.RISCV64
