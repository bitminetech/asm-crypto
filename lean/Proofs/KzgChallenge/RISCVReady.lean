import Proofs.KzgChallenge.RISCVTranscript
import Proofs.Poly1305.RISCV64TraceFlow
import Proofs.HMACSHA256.RISCV64FrameTrace
import Proofs.HMACSHA256.RISCV64Ranges

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (Addr CPU Memory Access)
open Crypto.Poly1305.RISCV64 (Op DataGrants observations)
open Crypto.HMACSHA256.RISCV64 (enterCode runOpsEvents prologueEvents write_of_grant)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

private theorem allows_after (op : Op) (s : CPU) (a : Access) (before : a.permitted s.mem = true)
    (isData : a.isData = true) : a.permitted (op.step s).mem = true := by
  cases a with
  | fetch => cases isData
  | read p w =>
    simp only [Access.permitted, Bool.and_eq_true] at before ⊢
    exact ⟨before.1, (op.memory_grants s p w.bytes).2 before.2⟩
  | write p w =>
    simp only [Access.permitted, Bool.and_eq_true] at before ⊢
    exact ⟨before.1, (op.memory_grants s p w.bytes).1.trans before.2⟩

set_option maxHeartbeats 3000000 in
theorem data_grants {ops : List Op} {s : CPU}
    (initial : ∀ event ∈ observations ops s, ∀ a ∈ event, a.isData = true → a.permitted s.mem = true) :
    DataGrants ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih =>
    refine ⟨List.all_eq_true.mpr ?_, ih ?_⟩
    · intro a present
      have original := List.mem_of_mem_drop present
      have data : a.isData = true := by
        cases op
        case core c =>
          cases c
          case core k =>
            cases k
            case scalar i =>
              rcases i with ⟨ins, length⟩
              cases ins <;> simp_all [Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
                Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, Access.isData]
            all_goals simp_all [Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
              Crypto.HMACSHA256.RISCV64.Op.accesses]
          all_goals simp_all [Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses]
        all_goals simp_all [Op.accesses]
      exact initial _ List.mem_cons_self a original data
    · intro event appears a present kind
      exact allows_after op s a
        (initial event (List.mem_cons_of_mem _ appears) a present kind) kind

theorem occurrences_lift (ops : List Crypto.HMACSHA256.RISCV64.Op) (s : CPU) :
    observations (ops.map fun op => Op.core (.core op)) s = runOpsEvents ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change op.accesses s :: observations (tail.map fun i => Op.core (.core i)) (op.step s) = _
    rw [ih]
    rfl

private theorem saved_region {image : Image} {base : Addr} (c : Invocation image base) :
    (regionSlice (ownedStack c.cpu) 480 112).base = c.cpu.reg 2#5 - 112#64 := by
  change c.cpu.reg 2#5 - 592#64 + 480#64 = _
  bv_omega

set_option maxHeartbeats 2000000 in
theorem save_grants (s : CPU) (aligned : (s.reg 2#5 - 112#64).toNat % 8 = 0)
    (writable : s.mem.canWrite (s.reg 2#5 - 112#64) 112 = true) :
    DataGrants ((enterCode .key).map fun op => Op.core (.core op)) s := by
  apply data_grants
  rw [occurrences_lift, Crypto.HMACSHA256.RISCV64.enter_events]
  intro event hit a presents kind
  simp only [prologueEvents, Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize,
    Crypto.HMACSHA256.RISCV64.spillEvents, Crypto.HMACSHA256.RISCV64.frameSlots,
    Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at presents
    rcases presents with rfl | rfl
  all_goals try solve | change false = true at kind; contradiction
  all_goals
    simp only [if_pos True.intro, Nat.zero_add]
    apply write_of_grant aligned _ _ writable <;> decide

set_option maxHeartbeats 2000000 in
theorem prologue_grants {image : Image} {base : Addr} (c : Invocation image base) :
    DataGrants ((enterCode .key).map fun op => Op.core (.core op)) c.cpu := by
  let sp := c.cpu.reg 2#5 - 112#64
  let region := regionSlice (ownedStack c.cpu) 480 112
  have member : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have valid := c.valid _ (List.mem_append_right _ member)
  have subvalid := regionSlice_valid (ownedStack c.cpu) 480 112 valid (by change _ ≤ 592; decide)
  have writable : c.cpu.mem.canWrite sp 112 = true := by
    change c.cpu.mem.canWrite (c.cpu.reg 2#5 - 112#64) 112 = true
    rw [← saved_region c]
    have grant := caller_region_write c.cpu.mem region subvalid
      (fun p hit => c.writable p ⟨_, member,
        regionSlice_inside _ _ _ valid (by change _ ≤ 592; decide) p hit⟩) 0 112 (by change _ ≤ 112; decide)
    simpa using grant
  have aligned : sp.toNat % 8 = 0 := by
    have h := Crypto.HMACSHA256.stackRegion_aligned _ 112 c.stackAligned (by decide)
      (by have := c.availableStack; omega)
    change sp.toNat % 16 = 0 at h
    omega
  exact save_grants c.cpu aligned writable

end Crypto.Kzg.Challenge.RISCV64
