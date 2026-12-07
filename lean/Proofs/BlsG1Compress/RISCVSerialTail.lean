import Proofs.BlsG1Compress.RISCVTrace

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset cells_write8_outside)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.AES128CTR.RISCV64 (observations Op run_keeps_register)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

private theorem fixed_head (s : CPU) (r : Reg) (fixed : r ∈ ([3#5, 4#5] : List Reg)) :
    (headEnd s).reg r = s.reg r := by
  have holds : ∀ r ∈ ([3#5, 4#5] : List Reg),
      (∀ op ∈ capture, op.registerTarget ≠ some r) ∧ (∀ op ∈ scanStart, op.registerTarget ≠ some r) ∧
      (∀ op ∈ scanCode 6, op.registerTarget ≠ some r) ∧ (∀ op ∈ mark, op.registerTarget ≠ some r) := by
    decide +kernel
  obtain ⟨a, b, d, e⟩ := holds r fixed
  have scanShape : scanned (scanReady (captured s)) =
      Crypto.AES128CTR.RISCV64.runDecoded (scanCode 6) (scanReady (captured s)) := by
    change Crypto.Poly1305.RISCV64.execute (loopCode 6) (scanReady (captured s)) =
      Crypto.BlsFp2Sgn0.RISCV64.execute ((loopCode 6).map Op.core) (scanReady (captured s))
    rw [Crypto.BlsFp2Sgn0.RISCV64.lift_execute]
  change (Crypto.AES128CTR.RISCV64.runDecoded mark (scanned (scanReady (captured s)))).reg r = s.reg r
  rw [run_keeps_register _ _ _ e, scanShape, run_keeps_register _ _ _ d]
  change (Crypto.AES128CTR.RISCV64.runDecoded scanStart (Crypto.AES128CTR.RISCV64.runDecoded capture s)).reg r = s.reg r
  rw [run_keeps_register _ _ _ b, run_keeps_register _ _ _ a]

private theorem saved_on_entry {base : Addr} (c : Invocation base) (i : Fin 13) :
    (affineEntry c.cpu).mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (frameSlot i.val).register := by
  rw [(affine_entered c).memory, head_memory, (capture_effect c.cpu).memory]
  exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)

theorem output_base_mem {base : Addr} (c : Invocation base) : (output c.cpu).Contains (output c.cpu).base :=
  ⟨by omega, by change (output c.cpu).base.toNat < (output c.cpu).base.toNat + 48; omega⟩

attribute [local irreducible] emitted affineEntry headEnd

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem saved_after_emit {base : Addr} (c : Invocation base) {aff bytes sign : CPU}
    (f : AfterAffine base c.cpu aff) (g : AfterBytes base c.cpu aff bytes) (h : AfterSign base c.cpu bytes sign)
    (i : Fin 13) : (emitted sign).mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (frameSlot i.val).register := by
  refine (read64_eq_of_cells _ ?_).trans (saved_on_entry c i)
  intro j
  let p := savedBase c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have region : (savedArea c.cpu).Contains p := by
    change (savedArea c.cpu).Contains (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, saved_area_eq]
    exact caller_region_contains_offset _ (by
      rw [← saved_area_eq]
      exact regionSlice_valid _ 1488 104 (frame_valid c) (by change 1488 + 104 ≤ 1600; decide)) _ (by
        change 8 * i.val + j.val < 104
        have := i.isLt
        have := j.isLt
        omega)
  have inFrame := regionSlice_inside _ 1488 104 (frame_valid c) (by change 1488 + 104 ≤ 1600; decide) p region
  have out : ¬(output c.cpu).Contains p := fun overlap => c.stackOutput p ⟨inFrame, overlap⟩
  have affine : ¬(regionSlice (frame c.cpu) 0 1472).Contains p := fun overlap =>
    regionSlices_disjoint _ 0 1472 1488 104 (frame_valid c) (by decide)
      (by change 1488 + 104 ≤ 1600; decide) p ⟨overlap, region⟩
  have leaf : ¬(leafStack c.cpu).Contains p := fun overlap =>
    regionSlices_disjoint _ 976 400 1488 104 (frame_valid c) (by decide)
      (by change 1488 + 104 ≤ 1600; decide) p ⟨overlap, region⟩
  have flag : ¬(signArea c.cpu).Contains p := fun overlap =>
    regionSlices_disjoint _ 1472 8 1488 104 (frame_valid c) (by decide)
      (by change 1488 + 104 ≤ 1600; decide) p ⟨overlap, region⟩
  change (emitted sign).mem.cells p = (affineEntry c.cpu).mem.cells p
  have different : p ≠ (output c.cpu).base := by
    intro eq
    apply out
    rw [eq]
    exact output_base_mem c
  rw [(emit_effect sign).memory, h.cursor.output, cells_write8_outside _ _ _ _ different]
  exact (h.unchanged p flag leaf).trans ((g.unchanged p out leaf).trans (f.unchanged p affine))

private theorem origin_frame {base : Addr} (c : Invocation base) (p : Addr)
    (away : ¬(scope base c.cpu).exclusive p) : (affineEntry c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [(affine_entered c).memory, head_memory, (capture_effect c.cpu).memory]
  apply Crypto.HMACSHA256.ARM64.writeWords_outside
  apply Nat.le_of_not_gt
  intro inside
  have valid : (savedArea c.cpu).Valid :=
    regionSlice_valid _ 1488 104 (frame_valid c) (by change 1488 + 104 ≤ 1600; decide)
  have located : (savedArea c.cpu).Contains p := by
    have baseEq := congrArg Region.base (saved_area_eq c.cpu)
    have atOff := caller_region_contains_offset (savedArea c.cpu) valid (p - savedBase c.cpu).toNat
      (by change (p - savedBase c.cpu).toNat < 104; omega)
    rw [baseEq] at atOff
    change (savedArea c.cpu).Contains (savedBase c.cpu + BitVec.ofNat 64 (p - savedBase c.cpu).toNat) at atOff
    rw [Crypto.ARM64.Imported.address_reconstruct] at atOff
    exact atOff
  exact away (.inr (regionSlice_inside _ 1488 104 (frame_valid c)
    (by change 1488 + 104 ≤ 1600; decide) p located))

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  bytes : (readLimbs out.mem (output c.cpu).base).bytes = reference (point c.cpu)
  status : out.reg 10#5 = 0#64
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

def tailEvents (s : CPU) := observations emit s ++ observations finish (emitted s)


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem serial_tail {base : Addr} (c : Invocation base) {aff bytes sign : CPU}
    (first : AfterAffine base c.cpu aff) (second : AfterBytes base c.cpu aff bytes)
    (third : AfterSign base c.cpu bytes sign) (ctx : Context c sign) :
    Replay riscvInstructions base sign (tailEvents sign) (returned (emitted sign)) ∧ Result c (returned (emitted sign)) := by
  have mark := emit_effect sign
  have run := emit_native c third.cursor ctx
  have pc : (emitted sign).pc = base + 110#64 := by rw [mark.pc, third.cursor.pc, BitVec.add_assoc]; rfl
  have sp := mark.stack.trans third.cursor.stack
  have ended := finish_effect c sp (saved_after_emit c first second third)
  refine ⟨replay_append run (finish_native c pc sp (ctx.advance run)),
    ⟨?_, ended.status, ended.pc, ended.stack, ended.saved, ?_, ?_⟩⟩
  · rw [ended.memory]
    exact emitted_encoding c third
  · intro r member
    have fixedEntry : (affineEntry c.cpu).reg r = c.cpu.reg r := by
      unfold affineEntry
      exact (outer_call_fixed .affine (headEnd c.cpu) r member).trans (fixed_head c.cpu r member)
    exact (ended.fixed r member).trans ((mark.fixed r member).trans ((third.fixed r member).trans fixedEntry))
  · intro p _ away
    have awayOutput : ¬(output c.cpu).Contains p := fun a => away (.inl a)
    have awayFrame : ¬(frame c.cpu).Contains p := fun a => away (.inr a)
    have awayLeaf : ¬(leafStack c.cpu).Contains p := fun a => awayFrame (leaf_stack_inside c p a)
    have awaySign : ¬(signArea c.cpu).Contains p := fun a => awayFrame
      (regionSlice_inside _ 1472 8 (frame_valid c) (by change 1472 + 8 ≤ 1600; decide) p a)
    have awayAffine : ¬(regionSlice (frame c.cpu) 0 1472).Contains p := fun a => awayFrame
      (regionSlice_inside _ 0 1472 (frame_valid c) (by change 1472 ≤ 1600; decide) p a)
    have different : p ≠ (output c.cpu).base := by
      intro eq
      apply awayOutput
      rw [eq]
      exact output_base_mem c
    rw [ended.memory, mark.memory, third.cursor.output, cells_write8_outside _ _ _ _ different]
    exact (third.unchanged p awaySign awayLeaf).trans ((second.unchanged p awayOutput awayLeaf).trans
      ((first.unchanged p awayAffine).trans (origin_frame c p away)))

theorem tail_public {base : Addr} {a b : Invocation base} (same : SamePublic a.cpu b.cpu)
    {left right s t : CPU} (x : AfterSign base a.cpu left s) (y : AfterSign base b.cpu right t) : tailEvents s = tailEvents t := by
  have pc : s.pc = t.pc := x.cursor.pc.trans y.cursor.pc.symm
  have stack : s.reg 2#5 = t.reg 2#5 := by rw [x.cursor.stack, y.cursor.stack, same.stack]
  have dst : s.reg 18#5 = t.reg 18#5 := by rw [x.cursor.output, y.cursor.output, same.output]
  have nextPC : (emitted s).pc = (emitted t).pc := by rw [(emit_effect s).pc, (emit_effect t).pc, pc]
  have nextSP : (emitted s).reg 2#5 = (emitted t).reg 2#5 := by rw [(emit_effect s).stack, (emit_effect t).stack, stack]
  rw [tailEvents, tailEvents, emit_public pc stack dst, finish_public nextPC nextSP]

end Crypto.BlsG1Compress.RISCV64
