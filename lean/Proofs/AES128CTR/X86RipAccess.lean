import Proofs.AES128CTR.X86FixedAccess

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (AccessForm)
open Crypto.Poly1305.X86_64 (DataPermitted execute_live_before)

private def ripRelative (f : AccessForm) : Bool := f.ea.ripRel && f.ea.seg.isNone

def ripOperands : List Instr → Nat → Option (List DataAccess)
  | [], _ => some []
  | i :: tail, off => do
    let forms ← ctrAccessForms i
    if forms.all ripRelative then
      let next := off + i.len
      let rest ← ripOperands tail next
      some (forms.map (fun f => ⟨f.write, BitVec.ofNat 64 next + f.ea.disp, f.bytes⟩) ++ rest)
    else none

private theorem rip_eval (f : AccessForm) (s : Cpu) (base : Val) (off : Nat)
    (relative : ripRelative f = true) :
    f.eval s (base + BitVec.ofNat 64 off) = ⟨f.write, base + (BitVec.ofNat 64 off + f.ea.disp), f.bytes⟩ := by
  obtain ⟨rip, segment⟩ := Bool.and_eq_true_iff.mp relative
  simp only [AccessForm.eval, Ea.addr, Ea.offset, rip, if_true, Option.isNone_iff_eq_none.mp segment, BitVec.add_assoc]

theorem DataGrants.of_rip {a : Authority} (base : Val) (s : Cpu) (ops : List Instr) (off : Nat)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (live : (execute ops s).ms = none) (checked : ops.all (fun i => operationChecked i && linear i) = true)
    (operands : List DataAccess) (found : ripOperands ops off = some operands)
    (grant : ∀ f ∈ operands, DataPermitted a {f with address := base + f.address}) :
    DataGrants a ops s := by
  induction ops generalizing s off operands with
  | nil => exact True.intro
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    obtain ⟨known, straight⟩ := checked.1
    obtain ⟨forms, resolved, found⟩ := Option.bind_eq_some_iff.mp found
    by_cases relative : forms.all ripRelative = true
    · rw [if_pos relative] at found
      obtain ⟨rest, later, full⟩ := Option.bind_eq_some_iff.mp found
      obtain rfl := Option.some.inj full
      let next := step op s
      have tailLive : (execute tail next).ms = none := live
      have active := execute_live_before tail next tailLive
      have start := execute_live_before (op :: tail) s live
      have cursor : next.rip = base + BitVec.ofNat 64 (off + op.len) := by
        rw [show next.rip = _ from (operation_checked known).next_pc start active straight, pc, BitVec.ofNat_add, BitVec.add_assoc]
      refine ⟨⟨forms.map (AccessForm.eval s (s.rip + BitVec.ofNat 64 op.len)), ?_, ?_⟩,
        ih next _ cursor tailLive checked.2 rest later ?_⟩
      · rw [ctr_access_forms op s (operation_checked known), resolved, Option.map_some]
      · intro f present
        obtain ⟨operand, inside, rfl⟩ := List.mem_map.mp present
        have access := rip_eval operand s base (off + op.len) (List.all_eq_true.mp relative operand inside)
        rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add, access]
        exact grant _ (List.mem_append_left _ (List.mem_map.mpr ⟨operand, inside, rfl⟩))
      · intro f inside
        exact grant f (List.mem_append_right _ inside)
    · simp [relative] at found

end Crypto.AES128CTR.X86_64
