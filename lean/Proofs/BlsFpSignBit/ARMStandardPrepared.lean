import Proofs.BlsFpSignBit.ARMStandardCall
import Proofs.BlsFpCanonical.ARMStandardPrepared
import Proofs.Poly1305.ARM64Local

namespace Crypto.BlsFpSignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite writeWords_outside read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted localInstruction local_codeLoaded)
open Crypto.BlsFpNeg.ARM64 (readWords)

structure CallFacts {base : Word} (c : Invocation base) : Prop where
  stack : (called c.cpu).sp = locals c.cpu
  destination : (called c.cpu).readReg64 .x1 = locals c.cpu
  input : (called c.cpu).readReg64 .x0 = (inputRegion c.cpu).base
  retained : (called c.cpu).readReg64 .x19 = (outputRegion c.cpu).base
  pc : (called c.cpu).pc = canonicalBase base
  link : (called c.cpu).readReg64 .lr = base + 44#64
  live : (called c.cpu).status = .Running
  memory : (called c.cpu).mem = frameMem c.cpu 96#64

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

attribute [local irreducible] called entered

private theorem branch_link (s : State) (next link : Word) :
    ((s.writeReg64 .lr link).setPC next).readReg64 .lr = link := by
  simp [State.setPC, State.readReg64, State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem branch_stack (s : State) (next link : Word) :
    ((s.writeReg64 .lr link).setPC next).sp = s.sp := rfl

private theorem branch_status (s : State) (next link : Word) :
    ((s.writeReg64 .lr link).setPC next).status = s.status := rfl

private theorem branch_memory (s : State) (next link : Word) :
    ((s.writeReg64 .lr link).setPC next).mem = s.mem := rfl

private theorem branch_pc (s : State) (next link : Word) :
    ((s.writeReg64 .lr link).setPC next).pc = next := rfl

theorem Invocation.call_facts {base : Word} (c : Invocation base) : CallFacts c := by
  have entry := entry_facts c.cpu
  have branch := call_effect base c.cpu c.pc
  have regs (r : BitVec 5) (distinct : r ≠ 30#5) :
      (called c.cpu).readReg64 (.gpr r) = (entered c.cpu).readReg64 (.gpr r) :=
    (congrArg (fun s => s.readReg64 (.gpr r)) branch).trans
      (Crypto.BlsFpCanonical.ARM64.StandardCall.branch_reg _ _ _ _ distinct)
  exact ⟨(congrArg State.sp branch).trans ((branch_stack _ _ _).trans entry.stack),
    (regs 1 (by decide)).trans entry.destination, (regs 0 (by decide)).trans entry.input,
    (regs 19 (by decide)).trans entry.retained, (congrArg State.pc branch).trans (branch_pc _ _ _),
    (congrArg (fun s => s.readReg64 .lr) branch).trans (branch_link _ _ _),
    (congrArg State.status branch).trans ((branch_status _ _ _).trans (entry.live.trans c.live)),
    (congrArg State.mem branch).trans ((branch_memory _ _ _).trans entry.memory)⟩

theorem run_keeps_code {ops : List Arm64.Instr} (s : State) {image : Arm64.Program}
    (allowed : ops.all localInstruction = true) (loaded : image.CodeLoaded s.mem) :
    image.CodeLoaded (runDecoded ops s).mem := by
  induction ops generalizing s with
  | nil => exact loaded
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact ih _ allowed.2 (local_codeLoaded i allowed.1 s loaded)

theorem Invocation.preserves_code {base : Word} (c : Invocation base) {image : Arm64.Program}
    (loaded : image.CodeLoaded c.cpu.mem) : image.CodeLoaded (called c.cpu).mem := by
  have loadedAtEntry : image.CodeLoaded (runDecoded beforeCall c.cpu).mem :=
    run_keeps_code c.cpu (checkStraightLine_permitted prefix_decodes) loaded
  have entry : image.CodeLoaded (entered c.cpu).mem :=
    (congrArg (fun s => image.CodeLoaded s.mem) c.enters).mp loadedAtEntry
  have same : (called c.cpu).mem = (entered c.cpu).mem :=
    (congrArg State.mem (call_effect base c.cpu c.pc)).trans (branch_memory _ _ _)
  exact (congrArg image.CodeLoaded same).mpr entry

theorem CallFacts.read {base : Word} {c : Invocation base} (h : CallFacts c) {p : Word} {n : Nat}
    (allowed : c.cpu.mem.canRead p n = true) : (called c.cpu).mem.canRead p n = true := by
  rw [h.memory, frameMem]
  exact writeWords_canRead _ _ _ _ _ _ allowed

theorem CallFacts.write {base : Word} {c : Invocation base} (h : CallFacts c) {p : Word} {n : Nat}
    (allowed : c.cpu.mem.canWrite p n = true) : (called c.cpu).mem.canWrite p n = true := by
  rw [h.memory, frameMem]
  simpa only [writeWords_canWrite] using allowed

private theorem saved_region (s : State) : s.sp - 96#64 = (stackRegion s).base + 224#64 := by
  simp only [stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem CallFacts.frame {base : Word} {c : Invocation base} (h : CallFacts c) (p : Word)
    (outside : ¬(stackRegion c.cpu).Contains p) : (called c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have away := caller_outside_delta _ c.stackValid p outside
  have gap : 96 ≤ (p - (c.cpu.sp - 96#64)).toNat := by
    rw [saved_region, ← BitVec.sub_sub, BitVec.toNat_sub_of_le]
    · change 96 ≤ (p - (stackRegion c.cpu).base).toNat - 224
      change 320 ≤ (p - (stackRegion c.cpu).base).toNat at away
      omega
    · exact (by change 224 ≤ (p - (stackRegion c.cpu).base).toNat; exact Nat.le_trans (by decide : 224 ≤ 320) away)
  rw [h.memory, frameMem, writeWords_outside _ _ _ _ _ gap]

theorem CallFacts.readWord {base : Word} {c : Invocation base} (h : CallFacts c)
    (r : Region) (valid : r.Valid) (apart : (stackRegion c.cpu).Disjoint r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (called c.cpu).mem.read64 (r.base + BitVec.ofNat 64 off) = c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro j
  apply h.frame
  intro stack
  apply apart _ ⟨stack, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset r valid _ (by have := j.isLt; omega)

theorem CallFacts.readBlock {base : Word} {c : Invocation base} (h : CallFacts c)
    (r : Region) (valid : r.Valid) (apart : (stackRegion c.cpu).Disjoint r) (fits : 48 ≤ r.bytes) :
    readWords (called c.cpu).mem r.base = readWords c.cpu.mem r.base := by
  have low := h.readWord r valid apart 0 (by omega)
  simp only [BitVec.add_zero] at low
  have atWord (off : Nat) (inside : off + 8 ≤ r.bytes) := h.readWord r valid apart off inside
  have a : (called c.cpu).mem.read64 (r.base + (8 : Word)) = c.cpu.mem.read64 (r.base + (8 : Word)) := atWord 8 (by omega)
  have b : (called c.cpu).mem.read64 (r.base + (16 : Word)) = c.cpu.mem.read64 (r.base + (16 : Word)) := atWord 16 (by omega)
  have d : (called c.cpu).mem.read64 (r.base + (24 : Word)) = c.cpu.mem.read64 (r.base + (24 : Word)) := atWord 24 (by omega)
  have e : (called c.cpu).mem.read64 (r.base + (32 : Word)) = c.cpu.mem.read64 (r.base + (32 : Word)) := atWord 32 (by omega)
  have f : (called c.cpu).mem.read64 (r.base + (40 : Word)) = c.cpu.mem.read64 (r.base + (40 : Word)) := atWord 40 (by omega)
  unfold readWords
  rw [low, a, b, d, e, f]

end Crypto.BlsFpSignBit.ARM64.StandardCall
