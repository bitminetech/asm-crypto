import Proofs.BlsPairingCheck.ARMActive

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

structure Entered (start : Arm64.State) (l : Layout) (i k : Nat) (site : Site) (s : Arm64.State) : Prop where
  target : s.pc = start.pc + BitVec.ofInt 64 site.delta
  stack : s.sp = (ARM64.stack start).child
  link : s.readReg64 .lr = site.linkValue start.pc
  args : site.arguments l i k s
  placed : ∀ j, (programAt start.pc j).CodeLoaded s.mem
  live : s.status = .Running

structure Launched (start : Arm64.State) (l : Layout) (i n k : Nat) (site : Site) (s : Arm64.State) : Prop where
  active : Active start l s
  setup : Setup site l i n k s (runDecoded site.args s)
  path : Path start.pc s (site.trace s) (site.child start.pc s)
  dispatch : Dispatch (stack start) (memory s) (memory (site.child start.pc s))
  entered : Entered start l i k site (site.child start.pc s)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}

theorem Active.launch (h : Active start l s) (site : Site)
    (pos : s.pc = start.pc + BitVec.ofNat 64 site.beginAt)
    (p : Setup site l i n k s (runDecoded site.args s)) :
    Launched start l i n k site s := by
  have d := p.dispatch start.pc start
  have live := p.fixed.live.trans h.live
  have path := site.replay (h.placed .wrapper) live pos p.pc
  refine ⟨h,p,path,d,site.target _ _,p.top _ h.top,site.link _ _,p.args.called _,?_,?_⟩
  · exact fun j => path.keeps_code (h.placed j)
  · exact live

theorem Launched.impact (h : Launched start l i n k site s) :
    Impact l (stack start) (memory s) (memory (site.child start.pc s)) :=
  Impact.dispatch h.dispatch h.active.fits l

theorem Launched.finish (h : Launched start l i n k site s)
    (run : Path start.pc (site.child start.pc s) es t)
    (post : Returned (site.child start.pc s) t)
    (changed : Impact l (stack start) (memory (site.child start.pc s)) (memory t)) :
    Path start.pc s (site.trace s ++ es) t ∧ Active start l t ∧
    Preserved s t ∧ Impact l (stack start) (memory s) (memory t) ∧
    t.pc = site.linkValue start.pc ∧ Pointers l i n k t ∧
    (site = .g2 → t.readReg64 .x25 = l.row k) := by
  obtain ⟨fixed,pc,pointers,row⟩ := h.setup.resume (base := start.pc) h.active.live post
  have impact := h.impact.trans changed
  have path := h.path.append run
  exact ⟨path,h.active.advance path fixed impact.keeps,fixed,impact,pc,pointers,row⟩

#print axioms Active.launch
#print axioms Launched.impact
#print axioms Launched.finish

end Crypto.BlsPairingCheck.ARM64
