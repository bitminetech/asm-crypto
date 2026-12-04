import Proofs.BlsG2Neg.RISCV64PrefixReplay
import Proofs.BlsG2Neg.RISCV64Scope
import Proofs.BlsG1Neg.RISCV64CopyGrants
import Proofs.BlsG1Neg.RISCV64FrameTrace

namespace Crypto.BlsG2Neg.RISCV64

open Crypto.Baseline
open Crypto.BlsG1Neg.RISCV64 (frameBase frameMemory frameEvents prologue_events
  data_grants_of_observations observations observations_append copyIterations copy_accesses)
open Crypto.RISCV64 (Addr CPU Access InRegion)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.Poly1305.RISCV64 (Op DataGrants execute)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)

private theorem no_data (site : Site) (s : CPU) : DataGrants (setupCode site) s := by
  cases site <;> exact ⟨rfl, rfl, rfl, True.intro⟩

private theorem argument_grants (s : CPU) : DataGrants arguments s := ⟨rfl, rfl, True.intro⟩

private theorem frame_aligned {base : Addr} (c : Invocation base) : (frameBase c.cpu).toNat % 8 = 0 := by
  have remainder : (c.cpu.reg 2#5).toNat % 8 = 0 := by have := c.stackAligned; omega
  rw [frameBase, BitVec.sub_eq_add_neg, BitVec.toNat_add,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, remainder]
  rfl

private theorem stack_access {base : Addr} (c : Invocation base) (i : Fin 13) :
    (Access.write (frameBase c.cpu + BitVec.ofNat 64 (8 * i.val)) .double).permitted c.cpu.mem = true := by
  have whole : c.cpu.mem.canWrite (frameBase c.cpu) 112 = true := by
    simpa only [BitVec.add_zero] using caller_region_write _ _ c.ownFrameValid
      (fun p h => c.writable p (.inr (c.ownFrameInside h))) 0 112 (show 0 + 112 ≤ 112 by decide)
  have inside : InRegion (frameBase c.cpu) 112 (frameBase c.cpu + BitVec.ofNat 64 (8 * i.val)) .double := by
    refine ⟨8 * i.val, ?_, ?_, rfl⟩
    · change 8 * i.val + 8 ≤ 112
      have := i.isLt
      omega
    · change 8 * i.val % 8 = 0
      omega
  exact inside.permitted_write (frame_aligned c) whole

private theorem store_seen (slots : List (Crypto.RISCV64.Reg × Nat)) (pc sp : Addr)
    {e : List Access} {a : Access} (seen : e ∈ frameEvents true pc sp slots) (belongs : a ∈ e)
    (data : a.isData = true) :
    ∃ slot ∈ slots, a = .write (sp + BitVec.ofNat 64 (8 * slot.2)) .double := by
  induction slots generalizing pc with
  | nil => simp [frameEvents] at seen
  | cons slot tail ih =>
    rcases slot with ⟨reg, i⟩
    rw [frameEvents] at seen
    rcases List.mem_cons.mp seen with rfl | later
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with rfl | rfl
      · cases data
      · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨slot, within, address⟩ := ih _ later
      exact ⟨slot, List.mem_cons_of_mem _ within, address⟩

private theorem entry_grants {base : Addr} (c : Invocation base) : DataGrants entry c.cpu := by
  apply data_grants_of_observations
  intro e seen a belongs data
  rw [entry, observations_append] at seen
  rw [show prologue = Crypto.BlsG1Neg.RISCV64.prologue by rfl, prologue_events] at seen
  have moves (s : CPU) :
      observations [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2] s =
        [[.fetch s.pc 2], [.fetch (s.pc + 2#64) 2]] := rfl
  rw [moves] at seen
  rcases List.mem_append.mp seen with prologue | move
  · rcases List.mem_cons.mp prologue with rfl | stores
    · obtain rfl := List.mem_singleton.mp belongs
      cases data
    · obtain ⟨slot, whereSlot, effect⟩ := store_seen saved.zipIdx _ _ stores belongs data
      have bounded : slot.2 < 13 := by
        have check : (saved.zipIdx.all (fun p => decide (p.2 < 13))) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp check _ whereSlot)
      rw [effect]
      exact stack_access c ⟨slot.2, bounded⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at move
    rcases move with rfl | rfl <;> obtain rfl := List.mem_singleton.mp belongs <;> cases data

theorem Invocation.coordinate_read {base : Addr} (c : Invocation base) (i : Fin 3) :
    c.cpu.mem.canRead (coordinate (source c.cpu) i) 96 = true := by
  have fit := i.isLt
  exact caller_region_read _ _ c.inputExtent (fun p h => c.readable p (.inl h)) _ _ (by
    change 96 * i.val + 96 ≤ 288
    omega)

theorem Invocation.coordinate_write {base : Addr} (c : Invocation base) (i : Fin 3) :
    c.cpu.mem.canWrite (coordinate (destination c.cpu) i) 96 = true := by
  have fit := i.isLt
  exact caller_region_write _ _ c.outputExtent (fun p h => c.writable p (.inl h)) _ _ (by
    change 96 * i.val + 96 ≤ 288
    omega)

private theorem coordinate_aligned (p : Addr) (i : Fin 3) (aligned : p.toNat % 8 = 0) :
    (coordinate p i).toNat % 8 = 0 := by
  refine InRegion.aligned (width := .double) (size := 288) ?_ aligned
  refine ⟨96 * i.val, ?_, ?_, rfl⟩
  · change 96 * i.val + 8 ≤ 288
    have := i.isLt
    omega
  · change 96 * i.val % 8 = 0
    omega

private theorem coordinate_zero (p : Addr) : coordinate p 0 = p := by
  change p + 0#64 = p
  exact BitVec.add_zero p

private theorem copy_arguments {site : Site} {s : CPU} {src dst : Addr}
    (sourceBase : s.reg 18#5 + sourceOffset site = src)
    (destinationBase : s.reg 9#5 + sourceOffset site = dst) :
    (copyStart site s).reg 29#5 = src ∧ (copyStart site s).reg 30#5 = dst ∧
      (copyStart site s).reg 7#5 = 12#64 := by
  have regs (t : CPU) (source target : Addr) (pc : Addr) :
      let u := {(((t.put 29#5 source).put 30#5 target).put 7#5 12#64) with pc}
      u.reg 29#5 = source ∧ u.reg 30#5 = target ∧ u.reg 7#5 = 12#64 := by
    simp (config := {decide := true}) [CPU.reg, CPU.put]
  have kept := regs s (s.reg 18#5 + sourceOffset site) (s.reg 9#5 + sourceOffset site) (s.pc + setupWidth site)
  exact ⟨kept.1.trans sourceBase, kept.2.1.trans destinationBase, kept.2.2⟩

private theorem copy_granted {site : Site} {s : CPU} {src dst : Addr}
    (sourceBase : s.reg 18#5 + sourceOffset site = src)
    (destinationBase : s.reg 9#5 + sourceOffset site = dst)
    (sourceAligned : src.toNat % 8 = 0) (destinationAligned : dst.toNat % 8 = 0)
    (canRead : s.mem.canRead src 96 = true) (canWrite : s.mem.canWrite dst 96 = true) :
    DataGrants (copyIterations 12) (copyStart site s) := by
  obtain ⟨source, target, length⟩ := copy_arguments sourceBase destinationBase
  have memory : (copyStart site s).mem = s.mem := rfl
  apply copy_accesses 12 _ (by decide) length
  · rwa [source]
  · rwa [target]
  · rw [memory, source]
    exact canRead
  · rw [memory, target]
    exact canWrite

set_option maxRecDepth 8192 in
theorem invocation_grants {base : Addr} (c : Invocation base) : PrefixGrants c.cpu := by
  have zero (p : Addr) : p + 0 = p := BitVec.add_zero p
  refine ⟨entry_grants c, no_data _ _, ?_, no_data _ _, ?_, argument_grants _⟩
  · obtain ⟨destinationBase, sourceBase, _⟩ := entered_regs c.cpu
    have xsrc : (entered c.cpu).reg 18#5 + sourceOffset .x = coordinate (source c.cpu) 0 := by
      simpa only [sourceOffset, zero, coordinate_zero] using sourceBase
    have xdst : (entered c.cpu).reg 9#5 + sourceOffset .x = coordinate (destination c.cpu) 0 := by
      simpa only [sourceOffset, zero, coordinate_zero] using destinationBase
    exact copy_granted xsrc xdst (coordinate_aligned _ _ c.inputAligned) (coordinate_aligned _ _ c.outputAligned)
      (writeWords_canRead _ _ _ _ _ _ (c.coordinate_read 0))
      (by simpa only [entered, frameMemory, Crypto.HMACSHA256.ARM64.writeWords_canWrite] using c.coordinate_write 0)
  · obtain ⟨destinationBase, sourceBase, _⟩ := first_copy_regs c.cpu
    have zsrc : (firstCopy c.cpu).reg 18#5 + sourceOffset .z = coordinate (source c.cpu) 2 :=
      congrArg (· + 192#64) sourceBase
    have zdst : (firstCopy c.cpu).reg 9#5 + sourceOffset .z = coordinate (destination c.cpu) 2 :=
      congrArg (· + 192#64) destinationBase
    have copied := first_copy_memory c.cpu
      (by simpa only [coordinateRegion, coordinate_zero] using coordinate_valid c.inputExtent 0)
      (by simpa only [coordinateRegion, coordinate_zero] using coordinate_valid c.outputExtent 0)
      (by simpa only [coordinateRegion, coordinate_zero] using coordinate_alias c.inputExtent c.outputExtent c.sameOrDisjoint 0)
    have before : (writeCoordinate (frameMemory c.cpu) (source c.cpu) (destination c.cpu)).canRead
          (coordinate (source c.cpu) 2) 96 = true := by
      unfold writeCoordinate frameMemory
      exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (c.coordinate_read 2))
    have write : (writeCoordinate (frameMemory c.cpu) (source c.cpu) (destination c.cpu)).canWrite
          (coordinate (destination c.cpu) 2) 96 = true := by
      simpa only [writeCoordinate, frameMemory, Crypto.HMACSHA256.ARM64.writeWords_canWrite] using c.coordinate_write 2
    exact copy_granted zsrc zdst (coordinate_aligned _ _ c.inputAligned) (coordinate_aligned _ _ c.outputAligned)
      ((congrArg (fun m : Arm64.Memory => m.canRead (coordinate (source c.cpu) 2) 96) copied).trans before)
      ((congrArg (fun m : Arm64.Memory => m.canWrite (coordinate (destination c.cpu) 2) 96) copied).trans write)

end Crypto.BlsG2Neg.RISCV64
