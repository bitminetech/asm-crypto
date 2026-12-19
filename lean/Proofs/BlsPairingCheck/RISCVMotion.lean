import Proofs.BlsPairingCheck.RISCVAffineRun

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

structure Motion (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) (s : Crypto.RISCV64.CPU) (es : Trace) (t : Crypto.RISCV64.CPU) : Prop where
  path : Path start sc s es t
  active : Active start sc l t
  fixed : Preserved s t
  impact : Impact l (stack start) (memory s) (memory t)

structure Before (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) (i n k : Nat) (site : Site) (s : Crypto.RISCV64.CPU) : Prop where
  active : Active start sc l s
  travel : Travel start l s
  pc : s.pc = start.pc + BitVec.ofNat 64 site.beginAt
  ptrs : Pointers l i n k s

structure After (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) (i n k : Nat) (site : Site)
    (s : Crypto.RISCV64.CPU) (es : Trace) (t : Crypto.RISCV64.CPU) : Prop extends Motion start sc l s es t where
  pc : t.pc = site.linkValue start.pc
  ptrs : Pointers l i n k t
  row : site = .g2 → t.reg 23 = l.row k

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}

theorem Motion.append {fs : Trace} (h : Motion start sc l s es t) (g : Motion start sc l t fs u) :
    Motion start sc l s (es ++ fs) u :=
  ⟨h.path.append g.path,g.active,h.fixed.trans g.fixed,h.impact.trans g.impact⟩

theorem Motion.travel (h : Motion start sc l s es t) (v : Travel start l s) : Travel start l t :=
  v.advance h.path h.impact.keeps

theorem Launched.after_call (a : Launched start sc l i n k site s)
    (run : Path start sc (site.child start.pc s) es t)
    (post : Returned (site.child start.pc s) t)
    (changed : Impact l (stack start) (memory (site.child start.pc s)) (memory t)) :
    After start sc l i n k site s (site.trace s ++ es) t := by
  obtain ⟨p,ac,f,h,pc,pt,r⟩ := a.finish run post changed
  exact ⟨⟨p,ac,f,h⟩,pc,pt,r⟩

theorem Before.events (h : Related start other) (one : Before start sc l i n k site s) (two : Before other rc l i n k site t) :
    site.trace s = site.trace t := by
  have pos : s.pc = t.pc := by rw [one.pc,two.pc,h.pc]
  exact site.public pos

theorem Before.g2 (h : Before start sc l i n k .g2 s) (hk : k < 4) :
    Launched start sc l i n k .g2 s :=
  h.active.launch .g2 h.pc (setup_g2 h.ptrs hk)

theorem Before.g1 (h : Before start sc l i n k .g1 s) (r : s.reg 23 = l.row k) :
    Launched start sc l i n k .g1 s :=
  h.active.launch .g1 h.pc (setup_g1 h.ptrs r)

theorem After.next_g1 (h : After start sc l i n k .g2 s es t) (v : Travel start l s) :
    Before start sc l i n k .g1 t :=
  ⟨h.active,h.toMotion.travel v,h.pc,h.ptrs⟩

#print axioms Motion.append
#print axioms Motion.travel
#print axioms Launched.after_call
#print axioms Before.events
#print axioms Before.g2
#print axioms Before.g1
#print axioms After.next_g1

end Crypto.BlsPairingCheck.RISCV64
