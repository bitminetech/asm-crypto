import Proofs.BlsFp2Sqrt.X86ScalarRun

namespace Crypto.BlsFp2Sqrt.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 20000

theorem addition_boundary {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (kind : (site i).routine = .addition) (reg : Entered c i s entry) (ctx : Context c entry)
    (left : (memoryWords entry (entry.regs.get .rsi)).value < modulus)
    (right : (memoryWords entry (entry.regs.get .rdx)).value < modulus) :
    BlsFpAdd.X86_64.Boundary entry := by
  have args := scalar_at reg (.inr kind)
  have pc : entry.rip = additionAt base := by rw [reg.target, kind]; rfl
  have pool : BlsFpAdd.X86_64.constantAddr entry = (poolArea base).base := by
    unfold BlsFpAdd.X86_64.constantAddr
    rw [pc]
    exact add_pool _
  have slot := slot_valid c (destination i)
  have ret : (nestedReturn c.cpu).Valid :=
    regionSlice_valid _ _ _ (frame_valid c) (by change 1008 + 8 ≤ 1264; decide)
  have separate : (nestedReturn c.cpu).Disjoint (X86_64.slot c.cpu (destination i)) :=
    regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 1008 + 8 ≤ 1016 + 48 * Fin.val (destination i); omega)
      (by have := (destination i).isLt; change 1016 + 48 * Fin.val (destination i) + 48 ≤ 1264; omega)
  refine ⟨left, right, ?_, ?_, ?_, scalar_return reg ▸ scalar_resume c i⟩
  · rw [pool]
    exact ctx.pool
  · intro j
    rw [pool, args.dst]
    apply caller_outside_delta _ slot
    intro inside
    have pooled := caller_region_contains_offset _ c.pool.extent j.val (by
      have := j.isLt; change j.val < 56; omega)
    exact c.exclusiveShared _ (.inl (slot_inside c _ _ inside)) (.inr (.inl (.inr (.inr (.inr (.inr pooled))))))
  · intro j
    rw [nested_stack_base reg, args.dst]
    exact caller_outside_delta _ slot _ (fun inside => separate _
      ⟨caller_region_contains_offset _ ret j.val j.isLt, inside⟩)

theorem addition_run {base : Val} {c : Invocation base} {i : Site} {s entry : Cpu}
    (kind : (site i).routine = .addition) (reg : Entered c i s entry) (ctx : Context c entry)
    (input : BlsFpAdd.X86_64.Boundary entry) :
    let out := execute BlsFpAdd.X86_64.code entry
    ∃ events, LinkedReplay (family base) c.authority entry events out ∧
      Crypto.P256.ModAdd.X86_64.Replay BlsFpAdd.x86Instructions (additionAt base) c.authority entry
        BlsFpAdd.X86_64.code events out ∧
      Nonempty (BlsFp2Square.X86_64.ScalarResult .add entry out) ∧
      BlsFp2Mul.X86_64.CapturedRegisters entry out := by
  have args := scalar_at reg (.inr kind)
  have pc : entry.rip = additionAt base := by rw [reg.target, kind]; rfl
  have output : (BlsFp2Mul.fieldRegion (entry.regs.get .rdi)).Valid := by
    rw [args.dst]
    exact slot_valid c _
  obtain ⟨events, path⟩ := BlsFpAdd.X86_64.path pc (ctx.loaded .addition) reg.live
    (addition_grants reg args) (c.codeRights .addition).separate
  exact ⟨events, lift_add path, path, BlsFp2Square.X86_64.addition_value entry reg.live input output,
    BlsFp2Mul.X86_64.addition_registers entry reg.live⟩

end Crypto.BlsFp2Sqrt.X86_64
