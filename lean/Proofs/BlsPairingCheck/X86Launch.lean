import Proofs.BlsPairingCheck.X86Active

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

structure Entered (start : X86.Cpu) (auth : Authority) (l : Layout) (i k : Nat) (site : Site) (s : X86.Cpu) : Prop where
  target : s.rip = start.rip + BitVec.ofInt 64 site.delta
  stack : s.regs.get .rsp = (X86_64.stack start).child
  link : s.mem.readSize .q (s.regs.get .rsp) = site.linkValue start.rip
  args : site.arguments l i k s
  placed : Placed start s auth
  live : s.ms = none

structure Launched (start : X86.Cpu) (auth : Authority) (l : Layout) (i n k : Nat) (site : Site) (s : X86.Cpu) : Prop where
  active : Active start auth l s
  setup : Setup site l i n k s (execute site.args s)
  path : Path start auth s (site.trace start.rip s) (site.child start.rip s)
  dispatch : Dispatch (stack start) (memory s) (memory (site.child start.rip s))
  entered : Entered start auth l i k site (site.child start.rip s)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}

theorem Active.launch (h : Active start auth l s) (site : Site)
    (pos : s.rip = start.rip + BitVec.ofNat 64 site.beginAt)
    (p : Setup site l i n k s (execute site.args s)) :
    Launched start auth l i n k site s := by
  have d := p.dispatch start.rip h.top h.fits
  have slot (j : Nat) (hj : j < 8) : CanWrite auth (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) := by
    rw [h.top]
    exact h.access.writes _ (.inr (.inr (Stack.link_in h.fits _
      (caller_region_contains_offset _ (Stack.link_valid h.fits) j hj))))
  have live := p.fixed.live.trans h.live
  have path := site.replay h.placed pos p.pc live p.fixed.stack (h.targets site) slot
  refine ⟨h,p,path,d,site.target _ _,p.top _ h.top,site.link _ _,p.args.called _,?_,?_⟩
  · exact h.placed.keep h.code (Impact.dispatch d h.fits l).keeps
  · exact live

theorem Launched.impact (h : Launched start auth l i n k site s) :
    Impact l (stack start) (memory s) (memory (site.child start.rip s)) :=
  Impact.dispatch h.dispatch h.active.fits l

theorem Launched.finish (h : Launched start auth l i n k site s)
    (run : Path start auth (site.child start.rip s) es t)
    (post : Returned (site.child start.rip s) t)
    (changed : Impact l (stack start) (memory (site.child start.rip s)) (memory t)) :
    Path start auth s (site.trace start.rip s ++ es) t ∧ Active start auth l t ∧
    Preserved s t ∧ Impact l (stack start) (memory s) (memory t) ∧
    t.rip = site.linkValue start.rip ∧ Pointers l i n k t ∧
    (site = .g2 → t.regs.get .rbx = l.row k) := by
  obtain ⟨fixed,pc,pointers,row⟩ := h.setup.resume (base := start.rip) h.active.live post
  have impact := h.impact.trans changed
  have path := h.path.append run
  exact ⟨path,h.active.advance path fixed impact.keeps,fixed,impact,pc,pointers,row⟩

#print axioms Active.launch
#print axioms Launched.impact
#print axioms Launched.finish

end Crypto.BlsPairingCheck.X86_64
