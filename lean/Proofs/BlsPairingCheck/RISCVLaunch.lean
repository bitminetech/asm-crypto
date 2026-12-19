import Proofs.BlsPairingCheck.RISCVActive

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

structure Entered (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) (i k : Nat) (site : Site) (s : Crypto.RISCV64.CPU) : Prop where
  target : s.pc = start.pc + BitVec.ofInt 64 site.delta
  stack : s.reg 2 = (RISCV64.stack start).child
  link : s.reg 1 = site.linkValue start.pc
  args : site.arguments l i k s
  placed : Placed start s
  perm : ScopedPermissions sc s.mem

structure Launched (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) (i n k : Nat) (site : Site) (s : Crypto.RISCV64.CPU) : Prop where
  active : Active start sc l s
  setup : Setup site l i n k s (runDecoded site.args s)
  path : Path start sc s (site.trace s) (site.child start.pc s)
  dispatch : Dispatch (stack start) (memory s) (memory (site.child start.pc s))
  entered : Entered start sc l i k site (site.child start.pc s)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}

theorem Active.launch (h : Active start sc l s) (site : Site)
    (pos : s.pc = start.pc + BitVec.ofNat 64 site.beginAt)
    (p : Setup site l i n k s (runDecoded site.args s)) :
    Launched start sc l i n k site s := by
  have d := p.dispatch start.pc start
  have path := site.replay h.placed h.perm pos p.pc
  refine ⟨h,p,path,d,site.target _ _,p.top _ h.top,site.link _ _,p.args.called _,?_,?_⟩
  · exact h.placed.keep h.code path.permissions (Impact.dispatch d h.fits l).keeps
  · exact h.perm.preserved path.permissions

theorem Launched.impact (h : Launched start sc l i n k site s) :
    Impact l (stack start) (memory s) (memory (site.child start.pc s)) :=
  Impact.dispatch h.dispatch h.active.fits l

theorem Launched.finish (h : Launched start sc l i n k site s)
    (run : Path start sc (site.child start.pc s) es t)
    (post : Returned (site.child start.pc s) t)
    (changed : Impact l (stack start) (memory (site.child start.pc s)) (memory t)) :
    Path start sc s (site.trace s ++ es) t ∧ Active start sc l t ∧
    Preserved s t ∧ Impact l (stack start) (memory s) (memory t) ∧
    t.pc = site.linkValue start.pc ∧ Pointers l i n k t ∧
    (site = .g2 → t.reg 23 = l.row k) := by
  obtain ⟨fixed,pc,pointers,row⟩ := h.setup.resume (base := start.pc) post
  have impact := h.impact.trans changed
  have path := h.path.append run
  exact ⟨path,h.active.advance path fixed impact.keeps,fixed,impact,pc,pointers,row⟩

#print axioms Active.launch
#print axioms Launched.impact
#print axioms Launched.finish

end Crypto.BlsPairingCheck.RISCV64
