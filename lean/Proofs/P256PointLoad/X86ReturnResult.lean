import Proofs.P256PointLoad.X86Compute
import Proofs.P256PointLoad.X86FinishPath

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted)

set_option maxRecDepth 21500
set_option maxHeartbeats 2000000

attribute [local irreducible] compareOutput selectOutcome

private theorem scan_grants {base : Val} {c : Invocation base} {s : Cpu} (engine : Engine c s) :
    ∀ access ∈ finishReads (s.regs.get .rsp), DataPermitted c.authority access := by
  unfold finishReads
  intro access occurs
  obtain ⟨off, member, rfl⟩ := List.mem_map.mp occurs
  have addressOf (i : Val) (present : i ∈ ([96, 104, 112, 120, 0, 8, 16, 24] : List Val)) :
      ∃ j : Nat, j + 8 ≤ 32 ∧ (i = BitVec.ofNat 64 j ∨ i = 96#64 + BitVec.ofNat 64 j) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, .inr rfl⟩
    · exact ⟨8, by decide, .inr rfl⟩
    · exact ⟨16, by decide, .inr rfl⟩
    · exact ⟨24, by decide, .inr rfl⟩
    · exact ⟨0, by decide, .inl rfl⟩
    · exact ⟨8, by decide, .inl rfl⟩
    · exact ⟨16, by decide, .inl rfl⟩
    · exact ⟨24, by decide, .inl rfl⟩
  obtain ⟨j, fits, which⟩ := addressOf off member
  have first : ((workAt c.cpu).slot .localX).base = s.regs.get .rsp := by
    simpa only [slotAddress, Crypto.P256.PointLoad.ARM64.Slot.owner, Crypto.P256.PointLoad.ARM64.Slot.offset,
      argumentValue, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using slot_address engine .localX
  have second : ((workAt c.cpu).slot .temporary).base = s.regs.get .rsp + 96#64 := slot_address engine .temporary
  rcases which with low | high
  · rw [low, ← first]
    exact permits_read (slot_read c .localX) j 8 fits
  · rw [high, ← BitVec.add_assoc, ← second]
    exact permits_read (slot_read c .temporary) j 8 fits

theorem curve_test {base : Val} {c : Invocation base} {s : Cpu} {x y : Nat}
    (engine : Engine c s) (values : (workAt c.cpu).Computed (byteView s.mem) x y) :
    (execute compareOutput s).flags.zf = true ↔ onCurve x y = true := by
  have lhs : slotWords s 96#64 = (workAt c.cpu).words (byteView s.mem) .temporary := by
    have address := slot_address engine .temporary
    change ((workAt c.cpu).slot .temporary).base = s.regs.get .rsp + 96#64 at address
    simp only [slotWords, WorkingMemory.words, address, Crypto.P256.ModAdd.ARM64.readLimbs, byteView_read64]
  have rhs : slotWords s 0#64 = (workAt c.cpu).words (byteView s.mem) .localX := by
    have address := slot_address engine .localX
    change ((workAt c.cpu).slot .localX).base = s.regs.get .rsp + 0#64 at address
    simp only [slotWords, WorkingMemory.words, address, Crypto.P256.ModAdd.ARM64.readLimbs, byteView_read64]
  calc
    _ ↔ slotWords s 96#64 = slotWords s 0#64 := (scan_effect s engine.running).accepts
    _ ↔ _ := by
      rw [lhs, rhs, ← words_value_injective.eq_iff, values.square, values.curve, ← check_montgomery]
      exact beq_iff_eq.symm

theorem return_coordinates_observed {base : Val} {c : Invocation base} {s : Cpu} {trace} {x y : Nat}
    (history : LinkedReplay (family base) c.authority c.cpu trace s) (engine : Engine c s)
    (site : s.rip = base + 434#64) (values : (workAt c.cpu).Computed (byteView s.mem) x y) :
    let body := selectOutcome (execute compareOutput s)
    let out := execute leave body
    LinkedReplay (family base) c.authority c.cpu (trace ++ finishTrace s ++ leaveTrace body) out ∧
      Returned c.cpu body out ∧
      out.regs.get .rax = (if onCurve x y then 0#64 else 5#64) ∧
      output_bytes (byteView out.mem) (outputAt c.cpu).base = fieldBytes x ++ fieldBytes y ++ fieldBytes 1 := by
  let scanned := execute compareOutput s
  let next := selectOutcome scanned
  have scan := scan_effect s engine.running
  have target : canonical (base + 494#64) = true := ((c.executable .parent).code 494 (by decide +kernel)).1
  have finishCanonical : canonical (scanned.rip + 7#64) = true := by
    rw [show scanned.rip = _ from scan.pc, site]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using target
  have chosen := outcome_effect scanned scan.running finishCanonical
  have finish := finish_observed site engine.running (engine.images .parent) (c.executable .parent)
    target (scan_grants engine)
  have keeps (r : GPR) (saved : r = .rbp ∨ r = .rbx ∨ r = .r15) : next.regs.get r = s.regs.get r :=
    (outcome_keeps scanned scan.running finishCanonical r saved).trans (scan_keeps s engine.running r saved)
  have stays : Engine c next := by
    refine ⟨fun image => finish.keeps_code (c.executable image) (engine.images image),
      (keeps .rbp (.inl rfl)).trans engine.input, (keeps .rbx (.inr (.inl rfl))).trans engine.output,
      (keeps .r15 (.inr (.inr rfl))).trans engine.pool, chosen.stack.trans (scan.stack.trans engine.stack),
      chosen.running, ?_⟩
    intro p held
    rw [show next.mem = _ from chosen.memory, show scanned.mem = _ from scan.memory]
    exact engine.saved p held
  have position : next.rip = base + 494#64 := by
    rw [show next.rip = _ from chosen.pc, show scanned.rip = _ from scan.pc, site]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have through := history.append finish
  obtain ⟨back, returned⟩ := leave_observed through stays position
  have zero := curve_test engine values
  have result : next.regs.get .rax = if onCurve x y then 0#64 else 5#64 := by
    rw [chosen.code, scan.status]
    by_cases accepts : scanned.flags.zf = true
    · rw [if_pos accepts, if_pos (zero.mp accepts)]
    · rw [if_neg accepts, if_neg (fun h => accepts (zero.mpr h))]
  refine ⟨through.append back, returned, returned.status.trans result, ?_⟩
  rw [returned.memory, show next.mem = _ from chosen.memory, show scanned.mem = _ from scan.memory]
  exact values.output

theorem return_coordinates {base : Val} {c : Invocation base} {s : Cpu} {trace} {x y : Nat}
    (history : LinkedReplay (family base) c.authority c.cpu trace s) (engine : Engine c s)
    (site : s.rip = base + 434#64) (values : (workAt c.cpu).Computed (byteView s.mem) x y) :
    ∃ events body out, LinkedReplay (family base) c.authority c.cpu events out ∧ Returned c.cpu body out ∧
      out.regs.get .rax = (if onCurve x y then 0#64 else 5#64) ∧
      output_bytes (byteView out.mem) (outputAt c.cpu).base = fieldBytes x ++ fieldBytes y ++ fieldBytes 1 := by
  obtain ⟨run, returned, code, output⟩ := return_coordinates_observed history engine site values
  exact ⟨_, _, _, run, returned, code, output⟩

end Crypto.P256.PointLoad.X86_64
