import Proofs.BlsFp2Sqrt.RISCVFlow
import Proofs.BlsFp2Sqrt.RISCVStart

namespace Crypto.BlsFp2Sqrt.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000


open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Reg Access reg_put reg_advance pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append runDecoded observations_length)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)

private theorem saved_word_shape {base : Addr} (c : Invocation base) {off : Addr} {r : Reg}
    (member : (off,r) ∈ savedSlots) :
    (⟨(workArea c.cpu).base+off, 8⟩ : Region) = regionSlice (frame c.cpu) (1120+off.toNat) 8 ∧
      1120 + off.toNat + 8 ≤ 1424 := by
  have room : off.toNat + 8 ≤ 304 := by
    simp only [savedSlots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h.1] <;> decide
  refine ⟨?_, by omega⟩
  change (⟨(frame c.cpu).base+1120#64+off, _⟩ : Region) = ⟨(frame c.cpu).base+BitVec.ofNat 64 (1120+off.toNat), _⟩
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem fold_saved_outside {base : Addr} (c : Invocation base) (m : Arm64.Memory)
    (slots : List (Addr × Reg)) (valid : ∀ x ∈ slots, x ∈ savedSlots)
    (p : Addr) (outside : ¬(frame c.cpu).Contains p) :
    (slots.foldl (fun mem (off, r) => mem.write64 ((workArea c.cpu).base+off) (c.cpu.reg r)) m).cells p =
      m.cells p := by
  induction slots generalizing m with
  | nil => rfl
  | cons x tail ih =>
    obtain ⟨off, r⟩ := x
    have held := valid (off,r) List.mem_cons_self
    obtain ⟨shape, room⟩ := saved_word_shape c held
    have validWord : (⟨(workArea c.cpu).base+off, 8⟩ : Region).Valid :=
      shape.symm ▸ regionSlice_valid _ _ _ (frame_valid c) room
    have inside : (⟨(workArea c.cpu).base+off, 8⟩ : Region).Contains p → (frame c.cpu).Contains p :=
      fun h => regionSlice_inside _ _ _ (frame_valid c) room p (shape ▸ h)
    have delta : 8 ≤ (p - ((workArea c.cpu).base+off)).toNat :=
      caller_outside_delta _ validWord p (fun h => outside (inside h))
    exact (ih _ (fun x h => valid x (List.mem_cons_of_mem _ h))).trans (write64_cells_outside _ _ _ _ delta)

private theorem saves_outside {base : Addr} (c : Invocation base) (l : List (Addr × Reg))
    (subset : ∀ x ∈ l, x ∈ savedSlots) (p : Addr) (outside : ¬(frame c.cpu).Contains p) :
    (writeSaves c.cpu (workArea c.cpu).base l).cells p = c.cpu.mem.cells p :=
  fold_saved_outside c c.cpu.mem l subset p outside

theorem captured_outside {base : Addr} (c : Invocation base) (p : Addr) (outside : ¬(frame c.cpu).Contains p) :
    (runDecoded capture c.cpu).mem.cells p = c.cpu.mem.cells p :=
  (congrArg (fun m : Arm64.Memory => m.cells p) (capture_effect c.cpu).memory).trans
    (saves_outside c savedSlots (fun _ h => h) p outside)

private theorem capture_public {base : Addr} {c d : Invocation base} (same : SamePublic c d) :
    observations capture c.cpu = observations capture d.cpu := by
  let prepare := addImmediate 2 2 (-304#64) 2
  have pc := c.pc.trans d.pc.symm
  have prevS : (prepare.step c.cpu).pc = c.cpu.pc+2#64 := rfl
  have prevT : (prepare.step d.cpu).pc = d.cpu.pc+2#64 := rfl
  have stack : (prepare.step c.cpu).reg 2 = (prepare.step d.cpu).reg 2 := by
    change ((c.cpu.advance 2).put 2 (c.cpu.reg 2 + (-304#64))).reg 2 =
      ((d.cpu.advance 2).put 2 (d.cpu.reg 2 + (-304#64))).reg 2
    rw [same.stack]
    simp [reg_put]
  have packet := sized_phase_public (s := prepare.step c.cpu) (t := prepare.step d.cpu)
    (show sizedPhaseChecked 304 [] [2] (savePacket savedSlots ++ captureTail) = true by decide +kernel)
    (by decide +kernel) (prevS.trans ((congrArg (· + 2#64) pc).trans prevT.symm))
    (by intro r h; change r ∈ ([2] : List Reg) at h; rw [List.mem_singleton] at h; subst r; exact stack)
  change [prepare.accesses c.cpu] ++ observations (savePacket savedSlots ++ captureTail) (prepare.step c.cpu) =
    [prepare.accesses d.cpu] ++ observations (savePacket savedSlots ++ captureTail) (prepare.step d.cpu)
  rw [packet]
  change [[Access.fetch c.cpu.pc 2]] ++ _ = [[Access.fetch d.cpu.pc 2]] ++ _
  rw [pc]

theorem capture_pair {base : Addr} {c d : Invocation base} (same : SamePublic c d) :
    ∃ trace, trace.length = capture.length ∧
      Native c c.cpu trace (runDecoded capture c.cpu) ∧ Native d d.cpu trace (runDecoded capture d.cpu) ∧
      AtCall c 0 (runDecoded capture c.cpu) ∧ AtCall d 0 (runDecoded capture d.cpu) := by
  have first := capture_run c
  have second := capture_run d
  rw [← capture_public same] at second
  refine ⟨_, observations_length _ _, .segment (i := .wrapper) (Mapped.initial c) c.permissions wrapper_sail first,
    .segment (i := .wrapper) (Mapped.initial d) d.permissions wrapper_sail second, ?_, ?_⟩
  · exact ⟨(capture_effect c.cpu).pc.trans (congrArg (· + 40#64) c.pc), captured_pointers c, (Context.initial c).advance first⟩
  · exact ⟨(capture_effect d.cpu).pc.trans (congrArg (· + 40#64) d.pc), captured_pointers d, (Context.initial d).advance (capture_run d)⟩

end Crypto.BlsFp2Sqrt.RISCV64
