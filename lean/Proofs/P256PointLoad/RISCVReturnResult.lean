import Proofs.P256PointLoad.RISCVCompute
import Proofs.P256PointLoad.RISCVFinishPath

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (Op execute data_grants_of_events)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.PointLoad.ARM64 (differenceMask mask_zero)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

attribute [local irreducible] compareOutput finish

private theorem scan_grants {base : Addr} {c : Invocation base} {s : CPU} (engine : Engine c s) :
    ∀ access ∈ finishReads (s.reg 2), access.permitted s.mem = true := by
  unfold finishReads
  intro access occurs
  obtain ⟨off, member, rfl⟩ := List.mem_map.mp occurs
  have addressOf (i : Addr) (present : i ∈ ([96, 104, 112, 120, 0, 8, 16, 24] : List Addr)) :
      ∃ j : Nat, j % 8 = 0 ∧ j + 8 ≤ 32 ∧ (i = BitVec.ofNat 64 j ∨ i = 96#64 + BitVec.ofNat 64 j) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, by decide, .inr rfl⟩
    · exact ⟨8, by decide, by decide, .inr rfl⟩
    · exact ⟨16, by decide, by decide, .inr rfl⟩
    · exact ⟨24, by decide, by decide, .inr rfl⟩
    · exact ⟨0, by decide, by decide, .inl rfl⟩
    · exact ⟨8, by decide, by decide, .inl rfl⟩
    · exact ⟨16, by decide, by decide, .inl rfl⟩
    · exact ⟨24, by decide, by decide, .inl rfl⟩
  obtain ⟨j, align, fits, which⟩ := addressOf off member
  have first : ((workAt c.cpu).slot .localX).base = s.reg 2 := by
    simpa only [slotAddress, Crypto.P256.PointLoad.ARM64.Slot.owner, Crypto.P256.PointLoad.ARM64.Slot.offset,
      argumentValue, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using slot_address engine .localX
  have second : ((workAt c.cpu).slot .temporary).base = s.reg 2 + 96#64 := slot_address engine .temporary
  rcases which with low | high
  · rw [low, ← first]
    exact read_slot engine.geometry .localX j align fits
  · rw [high, ← BitVec.add_assoc, ← second]
    exact read_slot engine.geometry .temporary j align fits

def finishTrace (s : CPU) : List (List Access) :=
  let scanned := execute compareOutput s
  Crypto.AES128CTR.RISCV64.observations ((compareOutput ++ [compareResult]).map Crypto.AES128CTR.RISCV64.Op.core) s ++
    (if scanned.reg 14 = 0#64 then
      Crypto.AES128CTR.RISCV64.observations ([successStatus].map Crypto.AES128CTR.RISCV64.Op.core) (compareResult.step scanned)
    else [])

theorem finish_observed {base : Addr} {c : Invocation base} {s : CPU}
    (engine : Engine c s) (site : s.pc = base + 964#64) :
    Native c s (finishTrace s) (finish s) := by
  let scanned := execute compareOutput s
  let next := compareResult.step scanned
  have checked : Crypto.P256.ModAdd.RISCV64.Linked.checkFragment frameImage 964
      ((compareOutput ++ [compareResult]).map Crypto.AES128CTR.RISCV64.Op.core) = true := by decide +kernel
  have data := data_grants_of_events (compareOutput ++ [compareResult]) s
    (fun a h => scan_grants engine a (finish_observations s ▸ h))
  have body := parent_observed engine.geometry site checked data
  have bodyTarget : execute (compareOutput ++ [compareResult]) s = next := by rw [execute_append]; rfl
  rw [bodyTarget] at body
  unfold finish finishTrace
  change Native c s _ (if scanned.reg 14 = 0#64 then successStatus.step next else next)
  by_cases accepted : scanned.reg 14 = 0#64
  · have checkedStatus : (execute compareOutput s).reg 14 = 0#64 := accepted
    simp only [if_pos accepted, if_pos checkedStatus]
    have nextPC : next.pc = base + 1010#64 := by
      rw [show next.pc = _ from (status_branch scanned).1, if_pos accepted,
        show scanned.pc = _ from (scan_effect s).pc, site]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have mark : Crypto.P256.ModAdd.RISCV64.Linked.checkFragment frameImage 1010
        ([successStatus].map Crypto.AES128CTR.RISCV64.Op.core) = true := by decide +kernel
    have none : Crypto.Poly1305.RISCV64.DataGrants [successStatus] next := ⟨rfl, trivial⟩
    have after := parent_observed (body.keeps_geometry engine.geometry) nextPC mark none
    exact body.append after
  · have checkedStatus : (execute compareOutput s).reg 14 ≠ 0#64 := accepted
    simp only [if_neg accepted, if_neg checkedStatus]
    simpa only [List.append_nil] using body

theorem finish_keeps (s : CPU) (r : Reg) (saved : r = 18#5 ∨ r = 9#5 ∨ r = 27#5) :
    (finish s).reg r = s.reg r := by
  let scanned := execute compareOutput s
  let next := compareResult.step scanned
  have preserves : (compareOutput.map Crypto.AES128CTR.RISCV64.Op.core).all
      (fun op => !(op.registerTarget == some r)) = true := by
    rcases saved with rfl | rfl | rfl <;> decide +kernel
  have scans : scanned.reg r = s.reg r := by
    rw [show scanned = _ from (Crypto.AES128CTR.RISCV64.run_core compareOutput s).symm]
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    intro op member changes
    have checked := List.all_eq_true.mp preserves op member
    simp [changes] at checked
  have branch : next.reg r = scanned.reg r := Crypto.Poly1305.RISCV64.Op.keeps_register _ _ r (by rintro h; cases h)
  have mark : (successStatus.step next).reg r = next.reg r := by
    apply Crypto.Poly1305.RISCV64.Op.keeps_register
    rcases saved with rfl | rfl | rfl <;> decide +kernel
  unfold finish
  change (if scanned.reg 14 = 0#64 then successStatus.step next else next).reg r = _
  split
  · exact mark.trans (branch.trans scans)
  · exact branch.trans scans

theorem curve_test {base : Addr} {c : Invocation base} {s : CPU} {x y : Nat}
    (engine : Engine c s) (values : (workAt c.cpu).Computed s.mem x y) :
    (execute compareOutput s).reg 14 = 0#64 ↔ onCurve x y = true := by
  rw [(scan_effect s).mask]
  have lhs : slotWords s 96#64 = (workAt c.cpu).words s.mem .temporary := by
    have address := slot_address engine .temporary
    change ((workAt c.cpu).slot .temporary).base = s.reg 2 + 96#64 at address
    unfold slotWords WorkingMemory.words
    rw [address]
    rfl
  have rhs : slotWords s 0#64 = (workAt c.cpu).words s.mem .localX := by
    have address := slot_address engine .localX
    change ((workAt c.cpu).slot .localX).base = s.reg 2 + 0#64 at address
    unfold slotWords WorkingMemory.words
    rw [address]
    rfl
  change differenceMask (slotWords s 96#64) (slotWords s 0#64) = 0#64 ↔ _
  rw [mask_zero, lhs, rhs, ← words_value_injective.eq_iff, values.square, values.curve, ← check_montgomery]
  exact beq_iff_eq.symm

theorem return_coordinates_observed {base : Addr} {c : Invocation base} {s : CPU} {trace} {x y : Nat}
    (history : Native c c.cpu trace s) (engine : Engine c s) (site : s.pc = base + 964#64)
    (values : (workAt c.cpu).Computed s.mem x y) :
    ∃ out, Native c c.cpu (trace ++ finishTrace s ++ leaveTrace (finish s)) out ∧ Returned c.cpu (finish s) out ∧
      out.reg 10 = (if onCurve x y then 0#64 else 5#64) ∧
      output_bytes out.mem (outputAt c.cpu).base = fieldBytes x ++ fieldBytes y ++ fieldBytes 1 := by
  have finished := finish_observed engine site
  have effect := finish_effect s
  have stays : Engine c (finish s) := by
    refine ⟨finished.keeps_geometry engine.geometry, (finish_keeps s 18 (.inl rfl)).trans engine.input,
      (finish_keeps s 9 (.inr (.inl rfl))).trans engine.output, (finish_keeps s 27 (.inr (.inr rfl))).trans engine.pool,
      effect.stack.trans engine.stack, ?_⟩
    intro p held
    rw [effect.memory]
    exact engine.saved p held
  have position : (finish s).pc = base + 1012#64 := by
    rw [effect.pc, site]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  obtain ⟨back, returned⟩ := leave_observed stays position
  have zero : differenceMask (slotWords s 96#64) (slotWords s 0#64) = 0#64 ↔ onCurve x y = true :=
    (scan_effect s).mask ▸ curve_test engine values
  have result : (finish s).reg 10 = if onCurve x y then 0#64 else 5#64 := by
    rw [effect.status]
    change (if differenceMask (slotWords s 96#64) (slotWords s 0#64) = 0#64 then 0#64 else 5#64) = _
    by_cases accepted : differenceMask (slotWords s 96#64) (slotWords s 0#64) = 0#64
    · rw [if_pos accepted, if_pos (zero.mp accepted)]
    · rw [if_neg accepted, if_neg (fun h => accepted (zero.mpr h))]
  refine ⟨_, (history.append finished).append back, returned, returned.status.trans result, ?_⟩
  rw [returned.memory, effect.memory]
  exact values.output

theorem return_coordinates {base : Addr} {c : Invocation base} {s : CPU} {trace} {x y : Nat}
    (history : Native c c.cpu trace s) (engine : Engine c s) (site : s.pc = base + 964#64)
    (values : (workAt c.cpu).Computed s.mem x y) :
    ∃ events body out, Native c c.cpu events out ∧ Returned c.cpu body out ∧
      out.reg 10 = (if onCurve x y then 0#64 else 5#64) ∧
      output_bytes out.mem (outputAt c.cpu).base = fieldBytes x ++ fieldBytes y ++ fieldBytes 1 := by
  obtain ⟨out, reached, returned, code, output⟩ := return_coordinates_observed history engine site values
  exact ⟨_, _, out, reached, returned, code, output⟩

end Crypto.P256.PointLoad.RISCV64
