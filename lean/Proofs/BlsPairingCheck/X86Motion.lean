import Proofs.BlsPairingCheck.X86AffineRun

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

structure Motion (start : X86.Cpu) (auth : Authority) (l : Layout) (s : X86.Cpu) (es : Trace) (t : X86.Cpu) : Prop where
  path : Path start auth s es t
  active : Active start auth l t
  fixed : Preserved s t
  impact : Impact l (stack start) (memory s) (memory t)

structure Before (start : X86.Cpu) (auth : Authority) (l : Layout) (i n k : Nat) (site : Site) (s : X86.Cpu) : Prop where
  active : Active start auth l s
  travel : Travel start l s
  pc : s.rip = start.rip + BitVec.ofNat 64 site.beginAt
  ptrs : Pointers l i n k s

structure After (start : X86.Cpu) (auth : Authority) (l : Layout) (i n k : Nat) (site : Site)
    (s : X86.Cpu) (es : Trace) (t : X86.Cpu) : Prop extends Motion start auth l s es t where
  pc : t.rip = site.linkValue start.rip
  ptrs : Pointers l i n k t
  row : site = .g2 → t.regs.get .rbx = l.row k

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}

theorem Motion.append {fs : Trace} (h : Motion start auth l s es t) (g : Motion start auth l t fs u) :
    Motion start auth l s (es ++ fs) u :=
  ⟨h.path.append g.path,g.active,h.fixed.trans g.fixed,h.impact.trans g.impact⟩

theorem Motion.travel (h : Motion start auth l s es t) (v : Travel start l s) : Travel start l t :=
  v.advance h.path h.impact.keeps

theorem Launched.after_call (a : Launched start auth l i n k site s)
    (run : Path start auth (site.child start.rip s) es t)
    (post : Returned (site.child start.rip s) t)
    (changed : Impact l (stack start) (memory (site.child start.rip s)) (memory t)) :
    After start auth l i n k site s (site.trace start.rip s ++ es) t := by
  obtain ⟨p,ac,f,h,pc,pt,r⟩ := a.finish run post changed
  exact ⟨⟨p,ac,f,h⟩,pc,pt,r⟩

theorem Before.events (h : Related start other) (one : Before start auth l i n k site s) (two : Before other rights l i n k site t) :
    site.trace start.rip s = site.trace other.rip t := by
  have pos : s.rip = t.rip := by rw [one.pc,two.pc,h.pc]
  have top : s.regs.get .rsp = t.regs.get .rsp := by rw [one.active.top,two.active.top,h.stack]
  rw [h.pc]
  exact site.public _ pos top one.active.live two.active.live

theorem Before.g2 (h : Before start auth l i n k .g2 s) (hk : k < 4) :
    Launched start auth l i n k .g2 s :=
  h.active.launch .g2 h.pc (setup_g2 h.ptrs hk h.active.live)

theorem Before.g1 (h : Before start auth l i n k .g1 s) (r : s.regs.get .rbx = l.row k) :
    Launched start auth l i n k .g1 s :=
  h.active.launch .g1 h.pc (setup_g1 h.ptrs r h.active.live)

theorem After.next_g1 (h : After start auth l i n k .g2 s es t) (v : Travel start l s) :
    Before start auth l i n k .g1 t :=
  ⟨h.active,h.toMotion.travel v,h.pc,h.ptrs⟩

#print axioms Motion.append
#print axioms Motion.travel
#print axioms Launched.after_call
#print axioms Before.events
#print axioms Before.g2
#print axioms Before.g1
#print axioms After.next_g1

end Crypto.BlsPairingCheck.X86_64
