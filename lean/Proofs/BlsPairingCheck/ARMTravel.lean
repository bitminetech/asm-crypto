import Proofs.BlsPairingCheck.ARMAffineTable

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}

structure Travel (start : Arm64.State) (l : Layout) (s : Arm64.State) : Prop where
  kept : Keeps l (stack start).full (memory start) (memory s)
  reads : ∀ p, start.mem.canRead p 1 = true → s.mem.canRead p 1 = true

theorem Travel.advance (v : Travel start l s) (path : Path start.pc s es t)
    (h : Keeps l (stack start).full (memory s) (memory t)) : Travel start l t :=
  ⟨v.kept.trans h,fun p r => keep_read path p 1 (v.reads p r)⟩

theorem Launched.travel (a : Launched start l i n k site s) (v : Travel start l s) :
    Travel start l (site.child start.pc s) :=
  v.advance a.path a.impact.keeps

structure AffineData (start : Arm64.State) (l : Layout) : Prop where
  g1 : G1Table (g1Base start.pc) l (stack start).full (memory start)
  g1Read : ∀ p, BlsG1Affine.ARM64.constantMember (g1Base start.pc) p → start.mem.canRead p 1 = true
  g2 : G2Table (g2Base start.pc) l (stack start).full (memory start)
  g2Read : ∀ p, BlsG2Affine.ARM64.constantMember (g2Base start.pc) p → start.mem.canRead p 1 = true

theorem ChildEntry.g1_invocation (h : ChildEntry start l i k .g1 s)
    (data : AffineData start l) (v : Travel start l s)
    (hi : i < l.count) (hk : k < 4) (valid : (readPair (memory s) (l.current i)).Valid) :
    ∃ c : BlsG1Affine.ARM64.Invocation (g1Base start.pc), c.cpu = s := by
  exact h.g1_call hi hk valid data.g1 v.kept
    (fun p hit => v.reads p (data.g1Read p hit))

theorem ChildEntry.g2_invocation (h : ChildEntry start l i k .g2 s)
    (data : AffineData start l) (v : Travel start l s)
    (hi : i < l.count) (hk : k < 4) (valid : (readPair (memory s) (l.current i)).Valid) :
    ∃ c : BlsG2Affine.ARM64.Invocation (g2Base start.pc), c.cpu = s := by
  exact h.g2_call hi hk valid data.g2 v.kept
    (fun p hit => v.reads p (data.g2Read p hit))

#print axioms Travel.advance
#print axioms Launched.travel
#print axioms ChildEntry.g1_invocation
#print axioms ChildEntry.g2_invocation

end Crypto.BlsPairingCheck.ARM64
