import Proofs.KzgBitReversal.X86Sites
import Proofs.HMACSHA256.X86Return

namespace Crypto.KzgBitReversal.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (DataByte)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (saveCode saveSlots allocate releaseFrame release_step returnCode returnSlots
  restoreSlot popInstruction pop_step)
open Crypto.Poly1305.X86_64 (execute_append)

def WordGrant (rights : Authority) (writes : Bool) (a : Val) : Prop :=
  ∀ j < 8, canonical (a + BitVec.ofNat 64 j) = true ∧
    (if writes then rights.writable else rights.readable) (a + BitVec.ofNat 64 j)

theorem access_grant (rights : Authority) (writes : Bool) (a : Val) (grants : WordGrant rights writes a) :
    ∀ p, DataByte ⟨writes, a, 8⟩ p → canonical p = true ∧
      (if writes then rights.writable else rights.readable) p := by
  rintro _ ⟨j, h, rfl⟩
  exact grants j h

theorem push_access (s : Cpu) (r : GPR) (len : Nat) :
    localAccesses s ⟨.push .q (.reg r), len⟩ = some [⟨true, s.regs.get .rsp - 8#64, 8⟩] := rfl

theorem pop_access (s : Cpu) (r : GPR) (len : Nat) :
    localAccesses s ⟨.pop .q (.reg r), len⟩ = some [⟨false, s.regs.get .rsp, 8⟩] := rfl

private theorem grant_one (rights : Authority) (s : Cpu) (op : Instr) (writes : Bool) (a : Val)
    (observed : localAccesses s op = some [⟨writes, a, 8⟩])
    (grants : WordGrant rights writes a) : InstructionGrants rights op s := by
  refine ⟨_, observed, ?_⟩
  intro access present
  obtain rfl := List.mem_singleton.mp present
  cases writes <;> exact access_grant rights _ a grants

theorem push_stack (s : Cpu) (r : GPR) (len : Nat) (alive : s.ms = none) :
    (step ⟨.push .q (.reg r), len⟩ s).regs.get .rsp = s.regs.get .rsp - 8#64 ∧
      (step ⟨.push .q (.reg r), len⟩ s).ms = none := by
  rw [step_push_reg _ _ alive]
  simp [Cpu.push, Cpu.setReg, Value.writeView_q, Size.bytes, alive]

private theorem pushes_granted (rights : Authority) (slots : List (GPR × Nat)) (s : Cpu)
    (alive : s.ms = none)
    (grant : ∀ k, 0 < k → k ≤ slots.length → WordGrant rights true
      (s.regs.get .rsp - BitVec.ofNat 64 (8 * k))) :
    DataGrants rights ((slots.map fun (r, len) => ⟨.push .q (.reg r), len⟩) ++ [allocate .key]) s := by
  induction slots generalizing s with
  | nil => exact ⟨⟨[], rfl, by simp⟩, trivial⟩
  | cons slot tail ih =>
    let next := step ⟨.push .q (.reg slot.1), slot.2⟩ s
    obtain ⟨stack, live⟩ := push_stack s slot.1 slot.2 alive
    refine ⟨grant_one rights s _ true _ (push_access s slot.1 slot.2) (grant 1 (by decide) (by simp)), ?_⟩
    apply ih next live
    intro k positive within
    rw [stack, BitVec.sub_sub, ← show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    have sum : 8 + 8 * k = 8 * (k + 1) := by omega
    rw [sum]
    exact grant (k + 1) (by omega) (by simpa using Nat.succ_le_succ within)

theorem save_data (rights : Authority) (s : Cpu) (alive : s.ms = none)
    (grant : ∀ j < 56, let p := (stackRegion s).base + BitVec.ofNat 64 j
      canonical p = true ∧ rights.writable p) : DataGrants rights saveAndAllocate s := by
  change DataGrants rights (saveCode .key) s
  apply pushes_granted rights saveSlots s alive
  intro k positive within j inside
  change k ≤ 6 at within
  have offset : s.regs.get .rsp - BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j =
      (stackRegion s).base + BitVec.ofNat 64 (56 - 8 * k + j) := by
    rw [link_address s, BitVec.ofNat_add]
    have same : (56#64 - BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (56 - 8 * k) := by
      have sum : 56 - 8 * k + 8 * k = 56 := by omega
      have bvSum := congrArg (BitVec.ofNat 64) sum
      rw [BitVec.ofNat_add] at bvSum
      rw [← bvSum, BitVec.add_sub_cancel]
    simp only [BitVec.sub_eq_add_neg] at same ⊢
    rw [BitVec.add_assoc (stackRegion s).base, same, BitVec.add_assoc]
  rw [offset]
  exact grant _ (by omega)

private theorem pops_granted (rights : Authority) (slots : List (GPR × Nat)) (s : Cpu)
    (alive : s.ms = none) (saved : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    (grant : ∀ k ≤ slots.length, WordGrant rights false (s.regs.get .rsp + BitVec.ofNat 64 (8 * k))) :
    DataGrants rights (slots.map popInstruction ++ [⟨.ret, 1⟩]) s := by
  induction slots generalizing s with
  | nil =>
    have slot : WordGrant rights false (s.regs.get .rsp) := by simpa using grant 0 (by simp)
    exact ⟨grant_one rights s _ false _ rfl slot, trivial⟩
  | cons slot tail ih =>
    let next := step (popInstruction slot) s
    have step := pop_step s slot alive
    have live : next.ms = none := by rw [show next = _ from step]; exact alive
    have stack : next.regs.get .rsp = s.regs.get .rsp + 8#64 := by
      rw [show next = _ from step, restoreSlot, Regs.get_set_ne _ _ _ _ (saved slot List.mem_cons_self)]
      exact Regs.get_set_same _ _ _
    have slotGrant : WordGrant rights false (s.regs.get .rsp) := by simpa using grant 0 (by simp)
    refine ⟨grant_one rights s _ false _ (pop_access s slot.1 slot.2) slotGrant, ?_⟩
    apply ih next live (fun item member => saved item (List.mem_cons_of_mem _ member))
    intro k inside
    rw [stack, BitVec.add_assoc]
    change WordGrant rights false (s.regs.get .rsp + (BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * k)))
    rw [← BitVec.ofNat_add]
    have eq : 8 + 8 * k = 8 * (k + 1) := by omega
    rw [eq]
    exact grant (k + 1) (by simpa using Nat.succ_le_succ inside)

theorem exit_data (rights : Authority) (entry s : Cpu) (live : s.ms = none)
    (stack : s.regs.get .rsp = (stackRegion entry).base)
    (valid : (stackRegion entry).Valid)
    (grant : ∀ p, (stackRegion entry).Contains p → canonical p = true ∧ rights.readable p) :
    DataGrants rights exit s := by
  rw [epilogue_code]
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  change DataGrants rights (returnCode 8#64 4) (step clearStatus s)
  have eq := clear_effect s live
  change step clearStatus s = _ at eq
  rw [eq]
  have nextLive : (cleared s).ms = none := live
  have nextStack := (clear_status_rsp s).trans stack
  generalize cleared s = next at nextLive nextStack ⊢
  unfold returnCode
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ nextLive]
  apply pops_granted rights returnSlots (releaseFrame next 8#64 4) nextLive
  · intro slot has
    simp [returnSlots] at has
    rcases has with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro k within j inside
    change k ≤ 6 at within
    rw [releaseFrame, Regs.get_set_same, nextStack, BitVec.add_assoc, BitVec.add_assoc]
    change canonical ((stackRegion entry).base + (BitVec.ofNat 64 8 +
      (BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j))) = true ∧ _
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact grant _ (caller_region_contains_offset _ valid _ (by change 8 + (8 * k + j) < 64; omega))

end Crypto.KzgBitReversal.X86_64
