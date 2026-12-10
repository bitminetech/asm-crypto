import Proofs.BlsFpSignBit.RISCVStandardCall
import Proofs.BlsFpCanonical.RISCVStandardMemory
import Proofs.ARM64.ImportedMemoryLocality

namespace Crypto.BlsFpSignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpCanonical.RISCV64.StandardCall (frameBase frameMemory frame_words stack_sub)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_canWrite writeWords_canRead read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell canExec_cells_eq)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)

structure CallFacts (base : Addr) (s : CPU) : Prop where
  sp : (called s).reg 2#5 = frameBase s
  input : (called s).reg 10#5 = s.reg 10#5
  output : (called s).reg 11#5 = frameBase s
  retained : (called s).reg 9#5 = s.reg 11#5
  pc : (called s).pc = canonicalBase base
  link : (called s).reg 1#5 = continueAt base
  memory : (called s).mem = frameMemory s

private theorem reg_update_pc (s : CPU) (pc : Addr) (r : BitVec 5) :
    ({s with pc := pc} : CPU).reg r = s.reg r := by
  cases s
  rfl

private theorem mem_update_pc (s : CPU) (pc : Addr) :
    ({s with pc := pc} : CPU).mem = s.mem := by
  cases s
  rfl

private theorem pc_update (s : CPU) (pc : Addr) :
    ({s with pc := pc} : CPU).pc = pc := by
  cases s
  rfl

attribute [local irreducible] entered called

set_option maxRecDepth 16000 in
theorem Invocation.ready {base : Addr} (c : Invocation base) : CallFacts base c.cpu := by
  have entry := entry_facts c.cpu
  have callSite := entry.pc.trans (congrArg (· + 32#64) c.pc)
  have jump : called c.cpu = {((entered c.cpu).put 1#5 (continueAt base)) with pc := canonicalBase base} :=
    by unfold called; exact call_effect base (entered c.cpu) callSite
  let up := (entered c.cpu).put 1#5 (continueAt base)
  have after (r : BitVec 5) : (called c.cpu).reg r = up.reg r :=
    (congrArg (fun s : CPU => s.reg r) jump).trans (reg_update_pc up _ r)
  have other (r : BitVec 5) (ne : r ≠ 1#5) (nonzero : r ≠ 0#5) :
      (called c.cpu).reg r = (entered c.cpu).reg r := by
    rw [after]
    dsimp only [up]
    rw [Crypto.RISCV64.reg_put, if_neg ne]
    exact if_neg (show r ≠ (0 : BitVec 5) from nonzero)
  have link : (called c.cpu).reg 1#5 = continueAt base := by
    rw [after]
    dsimp only [up]
    rw [Crypto.RISCV64.reg_put]
    rfl
  exact ⟨(other 2 (by decide) (by decide)).trans entry.sp,
    (other 10 (by decide) (by decide)).trans entry.source,
    (other 11 (by decide) (by decide)).trans entry.destination,
    (other 9 (by decide) (by decide)).trans entry.retained, (congrArg CPU.pc jump).trans (pc_update up _), link,
    (congrArg CPU.mem jump).trans ((mem_update_pc up _).trans entry.memory)⟩

def scratchRegion (s : CPU) : Region := ⟨frameBase s, 48⟩
def saveRegion (s : CPU) : Region := ⟨frameBase s + 48#64, 104⟩

theorem Invocation.frame_address {base : Addr} (c : Invocation base) :
    (frameBase c.cpu).toNat = (c.cpu.reg 2#5).toNat - 160 :=
  stack_sub 160 (Nat.le_trans (by decide) c.stackRoom)

theorem Invocation.bottom_address {base : Addr} (c : Invocation base) :
    (stackRegion c.cpu).base.toNat = (c.cpu.reg 2#5).toNat - 400 :=
  stack_sub 400 c.stackRoom

theorem Invocation.save_address {base : Addr} (c : Invocation base) :
    (saveRegion c.cpu).base.toNat = (c.cpu.reg 2#5).toNat - 160 + 48 := by
  have room := c.stackRoom
  have limit := (c.cpu.reg 2#5).isLt
  change (frameBase c.cpu + 48#64).toNat = _
  rw [BitVec.toNat_add, c.frame_address, Nat.mod_eq_of_lt (by change (c.cpu.reg 2#5).toNat - 160 + 48 < 2 ^ 64; omega)]
  rfl

theorem Invocation.save_region {base : Addr} (c : Invocation base) :
    (saveRegion c.cpu).Valid ∧ ∀ p, (saveRegion c.cpu).Contains p → (stackRegion c.cpu).Contains p := by
  have room := c.stackRoom
  have limit := (c.cpu.reg 2#5).isLt
  constructor
  · change (saveRegion c.cpu).base.toNat + 104 ≤ 2 ^ 64
    rw [c.save_address]
    omega
  · intro p h
    change (saveRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (saveRegion c.cpu).base.toNat + 104 at h
    change (stackRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (stackRegion c.cpu).base.toNat + 400
    rw [c.save_address] at h
    rw [c.bottom_address]
    omega

theorem Invocation.scratch_region {base : Addr} (c : Invocation base) :
    (scratchRegion c.cpu).Valid ∧ ∀ p, (scratchRegion c.cpu).Contains p → (stackRegion c.cpu).Contains p := by
  have room := c.stackRoom
  have limit := (c.cpu.reg 2#5).isLt
  constructor
  · change (frameBase c.cpu).toNat + 48 ≤ 2 ^ 64
    rw [c.frame_address]
    omega
  · intro p h
    change (frameBase c.cpu).toNat ≤ p.toNat ∧ p.toNat < (frameBase c.cpu).toNat + 48 at h
    change (stackRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (stackRegion c.cpu).base.toNat + 400
    rw [c.frame_address] at h
    rw [c.bottom_address]
    omega

theorem Invocation.child_stack {base : Addr} (c : Invocation base) :
    Crypto.BlsFpCanonical.RISCV64.StandardCall.stackRegion (called c.cpu) = ⟨(stackRegion c.cpu).base, 240⟩ := by
  unfold Crypto.BlsFpCanonical.RISCV64.StandardCall.stackRegion
  rw [c.ready.sp, frameBase, BitVec.sub_sub]
  rfl

theorem Invocation.child_stack_region {base : Addr} (c : Invocation base) :
    (Crypto.BlsFpCanonical.RISCV64.StandardCall.stackRegion (called c.cpu)).Valid ∧
      ∀ p, (Crypto.BlsFpCanonical.RISCV64.StandardCall.stackRegion (called c.cpu)).Contains p → (stackRegion c.cpu).Contains p := by
  rw [c.child_stack]
  have valid := c.stackValid
  change (stackRegion c.cpu).base.toNat + 400 ≤ 2 ^ 64 at valid
  constructor
  · change (stackRegion c.cpu).base.toNat + 240 ≤ 2 ^ 64
    omega
  · intro p h
    have hi : p.toNat < (stackRegion c.cpu).base.toNat + 240 := h.2
    exact ⟨h.1, by change p.toNat < (stackRegion c.cpu).base.toNat + 400; omega⟩

private theorem child_scratch_disjoint {base : Addr} (c : Invocation base) :
    (Crypto.BlsFpCanonical.RISCV64.StandardCall.stackRegion (called c.cpu)).Disjoint (scratchRegion c.cpu) := by
  intro p ⟨inStack, scratch⟩
  rw [c.child_stack] at inStack
  have hi : p.toNat < (stackRegion c.cpu).base.toNat + 240 := inStack.2
  have lo : (frameBase c.cpu).toNat ≤ p.toNat := scratch.1
  have room := c.stackRoom
  rw [c.bottom_address] at hi
  rw [c.frame_address] at lo
  omega

theorem Invocation.frame {base : Addr} (c : Invocation base) (p : Addr)
    (outside : ¬(saveRegion c.cpu).Contains p) : (called c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have past := caller_outside_delta _ c.save_region.1 p outside
  rw [c.ready.memory, frame_words]
  exact writeWords_outside _ _ _ 13 p past

theorem Invocation.loaded_after_call {base : Addr} (c : Invocation base) (r : Image) :
    loaded r.bytes (r.address base) (called c.cpu) := by
  intro i fits
  have inCode := caller_region_contains_offset _ (c.imageValid r) i (by change i < byteLength r.bytes + 2; omega)
  have byte := c.frame _ (fun h => c.scopeSeparated _ (.inl ⟨r, inCode⟩) (.inr (c.save_region.2 _ h)))
  exact (congrArg UInt8.ofBitVec (read8_of_cell _ byte)).trans (c.images r i fits)

private theorem executable_after_call {base : Addr} (c : Invocation base) (r : Image) :
    (called c.cpu).mem.canExec (r.address base) (byteLength r.bytes + 2) = true := by
  rw [canExec_cells_eq _ c.cpu.mem _ _ ?_]
  · exact c.executable r
  · intro i inside
    exact c.frame _ (fun h => c.scopeSeparated _ (.inl ⟨r, caller_region_contains_offset _ (c.imageValid r) i inside⟩)
      (.inr (c.save_region.2 _ h)))

theorem Invocation.read_word {base : Addr} (c : Invocation base) (r : Region)
    (valid : r.Valid) (separate : (stackRegion c.cpu).Disjoint r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (called c.cpu).mem.read64 (r.base + BitVec.ofNat 64 off) = c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  have place : r.Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by have := i.isLt; omega)
  exact c.frame _ (fun h => separate _ ⟨c.save_region.2 _ h, place⟩)

theorem Invocation.read_words {base : Addr} (c : Invocation base) (r : Region)
    (valid : r.Valid) (separate : (stackRegion c.cpu).Disjoint r) (size : 48 ≤ r.bytes) :
    readLimbs (called c.cpu).mem r.base = readLimbs c.cpu.mem r.base := by
  have low := c.read_word r valid separate 0 (by omega)
  simp only [BitVec.add_zero] at low
  unfold readLimbs
  rw [low, c.read_word r valid separate 8 (by omega),
    c.read_word r valid separate 16 (by omega), c.read_word r valid separate 24 (by omega),
    c.read_word r valid separate 32 (by omega), c.read_word r valid separate 40 (by omega)]

theorem child_input {base : Addr} (c : Invocation base) :
    Crypto.BlsFpCanonical.RISCV64.StandardCall.inputRegion (called c.cpu) = inputRegion c.cpu := by
  unfold Crypto.BlsFpCanonical.RISCV64.StandardCall.inputRegion
  rw [c.ready.input]
  rfl

theorem child_output {base : Addr} (c : Invocation base) :
    Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion (called c.cpu) = scratchRegion c.cpu := by
  unfold Crypto.BlsFpCanonical.RISCV64.StandardCall.outputRegion
  rw [c.ready.output]
  rfl

private theorem uses_stack {base : Addr} (c : Invocation base) (p : Addr)
    (h : (Crypto.BlsFpCanonical.RISCV64.StandardCall.scope (canonicalBase base) (called c.cpu)).exclusive p) :
    (stackRegion c.cpu).Contains p := by
  rcases h with output | stack
  · exact c.scratch_region.2 _ (child_output c ▸ output)
  · exact c.child_stack_region.2 _ stack

private theorem pool_disjoint {base : Addr} (c : Invocation base) :
    (stackRegion c.cpu).Disjoint (constantsRegion base) :=
  fun p ⟨onStack, inPool⟩ => c.scopeSeparated p (.inr (.inl inPool)) (.inr onStack)

private theorem child_pool_disjoint {base : Addr} (c : Invocation base) :
    (stackRegion c.cpu).Disjoint (childConstantsRegion base) :=
  fun p ⟨onStack, inPool⟩ => c.scopeSeparated p (.inr (.inr (.inl inPool))) (.inr onStack)

private theorem mod_frame {base : Addr} (c : Invocation base) :
    (frameBase c.cpu).toNat % 16 = 0 := by
  have aligned := c.stackAlign
  have room := c.stackRoom
  rw [c.frame_address]
  omega

private theorem mod_return {base : Addr} (c : Invocation base) : (continueAt base).toNat % 2 = 0 := by
  have aligned : base.toNat % 2 = 0 := c.imageAlign .wrapper
  unfold continueAt
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  change (base.toNat + 36) % 2 = 0
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
def Invocation.child {base : Addr} (c : Invocation base) : Crypto.BlsFpCanonical.RISCV64.StandardCall.Invocation (canonicalBase base) where
  cpu := called c.cpu
  pc := c.ready.pc
  image := fun r => c.loaded_after_call (.child r)
  imageValid := fun r => c.imageValid (.child r)
  executable := fun r => executable_after_call c (.child r)
  codeAlign := c.imageAlign (.child .canonical)
  multiplyAlign := c.imageAlign (.child .multiply)
  stackAlign := c.ready.sp ▸ mod_frame c
  returnAlign := c.ready.link ▸ mod_return c
  inputAlign := child_input c ▸ c.inputAlign
  outputAlign := by
    rw [child_output]
    change (frameBase c.cpu).toNat % 8 = 0
    exact (Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_of_mod_eq_zero (mod_frame c))))
  constantAlign := c.childConstantsAlign
  stackRoom := by
    rw [c.ready.sp, c.frame_address]
    have := c.stackRoom
    omega
  stackValid := c.child_stack_region.1
  inputValid := child_input c ▸ c.inputValid
  outputValid := child_output c ▸ c.scratch_region.1
  constantValid := c.childConstantsValid
  stackInput := by rw [child_input]; exact fun p ⟨h,i⟩ => c.stackInput p ⟨c.child_stack_region.2 _ h, i⟩
  stackOutput := by rw [child_output]; exact child_scratch_disjoint c
  scopeSeparated := by
    intro p shared exclusive
    have onStack := uses_stack c p exclusive
    rcases shared with ⟨r, image⟩ | pool | ⟨input, _⟩
    · exact c.scopeSeparated p (.inl ⟨.child r, image⟩) (.inr onStack)
    · exact child_pool_disjoint c p ⟨onStack, pool⟩
    · exact c.stackInput p ⟨onStack, child_input c ▸ input⟩
  readInput p inside := by
    rw [c.ready.memory, frame_words]
    exact writeWords_canRead _ _ _ _ _ _ (c.readInput p (child_input c ▸ inside))
  readConstants p inside := by
    rw [c.ready.memory, frame_words]
    exact writeWords_canRead _ _ _ _ _ _ (c.readChildConstants p inside)
  readStack p inside := by
    rw [c.ready.memory, frame_words]
    exact writeWords_canRead _ _ _ _ _ _ (c.readStack p (c.child_stack_region.2 _ inside))
  writeStack p inside := by
    rw [c.ready.memory, frame_words, writeWords_canWrite]
    exact c.writeStack p (c.child_stack_region.2 _ inside)
  writeOutput p inside := by
    rw [c.ready.memory, frame_words, writeWords_canWrite]
    exact c.writeStack p (c.scratch_region.2 _ (child_output c ▸ inside))
  disjoint := by
    rw [child_input, child_output]
    exact fun p ⟨out, src⟩ => c.stackInput p ⟨c.scratch_region.2 _ out, src⟩
  inputCanonical := by
    rw [child_input, c.read_words _ c.inputValid c.stackInput (by change 48 ≤ 48; decide)]
    exact c.inputCanonical
  constants := (c.read_words _ c.childConstantsValid (child_pool_disjoint c) (by change 48 ≤ 56; decide)).trans c.childConstants
  inverse := (c.read_word _ c.childConstantsValid (child_pool_disjoint c) 48 (by change 48 + 8 ≤ 56; decide)).trans c.childInverse

end Crypto.BlsFpSignBit.RISCV64.StandardCall
