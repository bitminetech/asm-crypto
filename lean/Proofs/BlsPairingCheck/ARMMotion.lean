import Proofs.BlsPairingCheck.ARMAffineRun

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

structure Motion (start : Arm64.State) (l : Layout) (s : Arm64.State) (es : Trace) (t : Arm64.State) : Prop where
  path : Path start.pc s es t
  active : Active start l t
  fixed : Preserved s t
  impact : Impact l (stack start) (memory s) (memory t)

structure Before (start : Arm64.State) (l : Layout) (i n k : Nat) (site : Site) (s : Arm64.State) : Prop where
  active : Active start l s
  travel : Travel start l s
  pc : s.pc = start.pc + BitVec.ofNat 64 site.beginAt
  ptrs : Pointers l i n k s

structure After (start : Arm64.State) (l : Layout) (i n k : Nat) (site : Site)
    (s : Arm64.State) (es : Trace) (t : Arm64.State) : Prop extends Motion start l s es t where
  pc : t.pc = site.linkValue start.pc
  ptrs : Pointers l i n k t
  row : site = .g2 → t.readReg64 .x25 = l.row k

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}

theorem Motion.append {fs : Trace} (h : Motion start l s es t) (g : Motion start l t fs u) :
    Motion start l s (es ++ fs) u :=
  ⟨h.path.append g.path,g.active,h.fixed.trans g.fixed,h.impact.trans g.impact⟩

theorem Motion.travel (h : Motion start l s es t) (v : Travel start l s) : Travel start l t :=
  v.advance h.path h.impact.keeps

theorem Launched.after_call (a : Launched start l i n k site s)
    (run : Path start.pc (site.child start.pc s) es t)
    (post : Returned (site.child start.pc s) t)
    (changed : Impact l (stack start) (memory (site.child start.pc s)) (memory t)) :
    After start l i n k site s (site.trace s ++ es) t := by
  obtain ⟨p,ac,f,h,pc,pt,r⟩ := a.finish run post changed
  exact ⟨⟨p,ac,f,h⟩,pc,pt,r⟩

theorem Before.events (h : Related start other) (one : Before start l i n k site s) (two : Before other l i n k site t) :
    site.trace s = site.trace t := by
  have pos : s.pc = t.pc := by rw [one.pc,two.pc,h.pc]
  have top : s.sp = t.sp := by rw [one.active.top,two.active.top,h.stack]
  exact site.public pos top

theorem Before.g2 (h : Before start l i n k .g2 s) (hk : k < 4) :
    Launched start l i n k .g2 s :=
  h.active.launch .g2 h.pc (setup_g2 h.ptrs hk)

theorem Before.g1 (h : Before start l i n k .g1 s) (r : s.readReg64 .x25 = l.row k) :
    Launched start l i n k .g1 s :=
  h.active.launch .g1 h.pc (setup_g1 h.ptrs r)

theorem After.next_g1 (h : After start l i n k .g2 s es t) (v : Travel start l s) :
    Before start l i n k .g1 t :=
  ⟨h.active,h.toMotion.travel v,h.pc,h.ptrs⟩

#print axioms Motion.append
#print axioms Motion.travel
#print axioms Launched.after_call
#print axioms Before.events
#print axioms Before.g2
#print axioms Before.g1
#print axioms After.next_g1

end Crypto.BlsPairingCheck.ARM64
