import Proofs.BlsMillerAdd.X86One
import Proofs.BlsMillerAdd.X86Sum
import Proofs.BlsMillerAdd.Reframe

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4900000

namespace Crypto.BlsMillerAdd.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.BlsMiller (Layout Extents)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)

def stagedState (adx : Bool) (s : Cpu) := afterT (afterOne adx (afterQ s))

theorem stage_result (adx : Bool) {base : Val} {l : Layout} {s : Cpu}
    (v : l.Valid) (add : l.addition = true) (p : Pointers l s) (live : s.ms = none)
    (pc : s.rip = base + 297#64)
    (qHead : canonical (base + 308#64) = true) (tHead : canonical (base + 452#64) = true)
    (pool : Pool (byteView (afterQ s).mem) (l.work + 192#64) (constant adx base)) :
    Transfers l (byteView s.mem) (byteView (afterQ s).mem)
      (byteView (afterOne adx (afterQ s)).mem) (byteView (stagedState adx s).mem) ∧
    Pointers l (stagedState adx s) ∧ (stagedState adx s).rip = base + 470#64 ∧
    (stagedState adx s).ms = none := by
  obtain ⟨q,p1,k1,r1⟩ := q_effect v add p live (by rw [pc,BitVec.add_assoc]; exact qHead)
  have first : (afterQ s).rip = base + 326#64 := by rw [k1,pc,BitVec.add_assoc]; rfl
  obtain ⟨z,p2,k2,r2⟩ := one_effect adx p1 first r1 pool
  obtain ⟨t,p3,k3,r3⟩ := t_effect v p2 r2 (by rw [k2,BitVec.add_assoc]; exact tHead)
  refine ⟨⟨q,z,t⟩,p3,?_,r3⟩
  rw [stagedState,k3,k2,BitVec.add_assoc]
  rfl

theorem link_frame {entry : Cpu} (e : Extents (locations entry) 728)
    (s : Cpu) (link : Val) (p : Val) (outside : ¬(locations entry).spill.Contains p) :
    (byteView (s.mem.writeSize .q ((locations entry).work - 8#64) link)).cells p =
    (byteView s.mem).cells p := by
  have valid := (geometry entry).spill_valid e
  have fits : 1976 + 8 ≤ (locations entry).spill.bytes := by change 1984 ≤ 1984; decide
  have addr : (locations entry).work - 8#64 = (slice (locations entry).spill 1976 8).base := by
    change entry.regs.get .rsp - 728#64 - 8#64 = entry.regs.get .rsp - 2712#64 + 1976#64
    bv_omega
  rw [byteView_write64,addr]
  apply write64_cells_outside
  exact caller_outside_delta _ (slice_valid _ _ _ valid fits (by decide)) p
    (fun h => outside (slice_inside _ _ _ valid fits (by decide) p h))

theorem sum_prepared (adx : Bool) {base : Val} {entry s : Cpu}
    (e : Extents (locations entry) 728) (p : Pointers (locations entry) s) (live : s.ms = none)
    (pc : s.rip = base + 297#64)
    (qHead : canonical (base + 308#64) = true) (tHead : canonical (base + 452#64) = true)
    (pool : Pool (byteView (afterQ s).mem) ((locations entry).work + 192#64) (constant adx base))
    (receiver : canonical (base + BitVec.ofInt 64 (sumDelta adx)) = true) :
    let t := sumEntry adx (stagedState adx s)
    let l := locations entry
    Staged l (byteView s.mem) (byteView t.mem) ∧
    t.rip = base + BitVec.ofInt 64 (sumDelta adx) ∧ t.ms = none ∧
    (∀ a, ¬l.spill.Contains a → ¬(l.bank .work).Contains a →
      (byteView t.mem).cells a = (byteView s.mem).cells a) := by
  have v := layout_valid e
  obtain ⟨tx,regs,next,run⟩ := stage_result adx v rfl p live pc qHead tHead pool
  obtain ⟨target,ok,_,_,_,mem,_,_⟩ := sum_entry adx base _ entry run regs next receiver
  dsimp only
  rw [mem]
  refine ⟨(tx.staged v rfl).reframe v rfl ?_,target,ok,?_⟩
  · exact fun a h => link_frame e _ _ a (fun hit => v.spill .work a ⟨hit,h⟩)
  · exact fun a no nw => (link_frame e _ _ a no).trans (tx.frame v rfl a nw)

#print axioms stage_result
#print axioms link_frame
#print axioms sum_prepared

end Crypto.BlsMillerAdd.X86_64
