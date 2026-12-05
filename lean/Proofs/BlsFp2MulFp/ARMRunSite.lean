import Proofs.BlsFp2MulFp.ARMDispatch

namespace Crypto.BlsFp2MulFp.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFp2Mul (fieldValue fieldRegion read_field_agree coefficientAddress FieldWrite)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_perm writeWords_canRead)

def ImagesLoaded (base : Word) (state : Arm64.State) := ∀ image : Image, (image.program base).CodeLoaded state.mem

def resultState (site : Site) (curr : Arm64.State) := runDecoded Crypto.BlsFpMul.ARM64.code (entered site curr)

theorem loaded_after_replay {base : Word} {s t : Arm64.State} {program : Arm64.Program}
    {code : List Arm64.Instr} {events : List InstructionObservation}
    (replay : Replay program s code events t) (admitted : code.all Crypto.Poly1305.ARM64.localInstruction = true)
    (loaded : ImagesLoaded base s) : ImagesLoaded base t :=
  fun i => recurse_load replay admitted (loaded i)

private theorem pure_args_live (s : Arm64.State) (site : Site) :
    (stateArgs site s).status = s.status := by
  have facts := enter_effect site s
  have eq : (entered site s).status = (stateArgs site s).status := by
    rw [entered, call, Crypto.Poly1305.ARM64.call_state]
    rfl
  exact eq.symm.trans facts.live

private theorem context_next {base : Word} (c : Invocation base) {site : Site} {curr entry out : Arm64.State}
    {words : BlsFpNeg.Words}
    (context : Context base c.cpu entry)
    (memory : out.mem = writeWords (BlsFpMul.ARM64.frameMemory entry) (entry.readReg64 .x0) words)
    (stores : ScalarStep (layout c.cpu) site.index curr.mem out.mem) (same : curr.mem = entry.mem) :
    Context base c.cpu out := by
  have keeps (p : Word) (inPool : (constants base).Contains p) : out.mem.cells p = entry.mem.cells p := by
    have spill : ¬(layout c.cpu).spill.Contains p :=
      fun h => c.stackPool p ⟨spill_inside c p h, inPool⟩
    have output : ¬(fieldRegion (coefficientAddress (layout c.cpu).output site.index)).Contains p :=
      fun h => c.outputPool p ⟨field_in_scope c (Destination site) p h, inPool⟩
    exact (stores.writes.outside p output).trans
      ((stores.spill p spill).trans (congrArg (fun mem : Arm64.Memory => mem.cells p) same))
  have words : (fieldRegion (constants base).base).Valid := by
    have h := c.poolValid
    change (constants base).base.toNat + 56 ≤ 2^64 at h
    change (constants base).base.toNat + 48 ≤ 2^64
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    rw [memory, BlsFpNeg.ARM64.writeWords, writeWords_perm, BlsFpMul.ARM64.frameMemory, writeWords_perm]
    exact context.permissions p
  · intro p n read
    rw [memory, BlsFpNeg.ARM64.writeWords, BlsFpMul.ARM64.frameMemory]
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (context.readable p n read))
  · rw [← context.modulus]
    apply read_field_agree _ words
    intro p inside
    apply keeps
    change (constants base).base.toNat ≤ p.toNat ∧ p.toNat < (constants base).base.toNat + 48 at inside
    change (constants base).base.toNat ≤ p.toNat ∧ p.toNat < (constants base).base.toNat + 56
    exact ⟨inside.1, by have := inside.2; omega⟩
  · rw [← context.inverse]
    apply read64_eq_of_cells _
    intro i
    apply keeps
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.poolValid _ (by change _ < 56; have := i.isLt; omega)

structure Stage {base : Word} (c : Invocation base) (site : Site) (s t : Arm64.State) where
  scalar : ScalarStep (layout c.cpu) site.index s.mem t.mem
  pointers : Pointers c.cpu t
  pc : t.pc = base + BitVec.ofNat 64 (site.armOffset + 4)
  live : t.status = .Running
  loaded : ImagesLoaded base t
  context : Context base c.cpu t

structure SiteRun (base : Word) (site : Site) (curr : Arm64.State) (events : List InstructionObservation) : Prop where
  spec : ∃ head tail,
    Replay (Image.wrapper.program base) curr (arguments site) head (stateArgs site curr) ∧
    Replay (Image.multiply.program base) (entered site curr) Crypto.BlsFpMul.ARM64.code tail (resultState site curr) ∧
    events = (head ++ [instructionObservation (call site) (stateArgs site curr)]) ++ tail

set_option maxRecDepth 19000 in
set_option maxHeartbeats 7000000 in
theorem one_stage {base : Word} (c : Invocation base) {curr : Arm64.State} (site : Site)
    (pointers : Pointers c.cpu curr) (pc : curr.pc = base + BitVec.ofNat 64 (setupOffset site))
    (live : curr.status = .Running) (loaded : ImagesLoaded base curr) (ctx : Context base c.cpu curr)
    (right : fieldValue curr.mem (layout c.cpu).scalar < modulus) :
    ∃ events, LinkedExecution base curr events (resultState site curr) ∧
      Nonempty (Stage c site curr (resultState site curr)) ∧ SiteRun base site curr events := by
  let entry := entered site curr
  let out := resultState site curr
  have effects := enter_effect site curr
  have target := call_link base site pc
  have entryLive : entry.status = .Running := effects.live.trans live
  have outIndex : (Destination site).base (layout c.cpu) =
      (layout c.cpu).output + BitVec.ofNat 64 site.offset := by cases site <;> rfl
  have inIndex : (Left site).base (layout c.cpu) =
      (layout c.cpu).input + BitVec.ofNat 64 site.offset := by cases site <;> rfl
  have place : CallState base c.cpu entry site :=
    ⟨target.1.trans (call_target _), by rw [effects.output, pointers.output, outIndex],
      by rw [effects.left, pointers.input, inIndex], effects.right.trans pointers.scalar, effects.sp.trans pointers.stack⟩
  have rightBound : fieldValue entry.mem (entry.readReg64 .x2) < modulus := by
    rw [effects.memory, place.right]
    exact right
  have ctxEntry : Context base c.cpu entry := by
    constructor
    · intro p; rw [effects.memory]; exact ctx.permissions p
    · intro p n allowed; rw [effects.memory]; exact ctx.readable p n allowed
    · rw [effects.memory]; exact ctx.modulus
    · rw [effects.memory]; exact ctx.inverse
  have ops := mul_operands c place ctxEntry rightBound
  obtain ⟨words, numeric, memory, returned, stack, sameLive, dst, src, scalar, _⟩ :=
    BlsFpMul.ARM64.serial entry ops
  have liveOut : out.status = .Running := sameLive.trans entryLive
  have beforeLive : (stateArgs site curr).status = .Running := (pure_args_live curr site).trans live
  obtain ⟨head, prepared⟩ := fragment_replay (fragments site) pc (loaded .wrapper) beforeLive
  have allowed := checkStraightLine_permitted (fragments site)
  have atArgs := loaded_after_replay prepared allowed loaded
  have branchMem : entry.mem = (stateArgs site curr).mem := by
    change (execute (call site) (stateArgs site curr)).mem = _
    rw [call, Crypto.Poly1305.ARM64.call_state]
    rfl
  have branch := linked_call site (call_pc base site pc) beforeLive (atArgs .wrapper)
  have atEntry : ImagesLoaded base entry := fun image => branchMem.symm ▸ atArgs image
  have raw := atEntry .multiply
  obtain ⟨tail, scalarPath⟩ := fragment_replay BlsFpMul.ARM64.image_decodes (by simpa using target.1) raw liveOut
  have replay := replay_linked (routine := .multiply) scalarPath BlsFpMul.ARM64.allowedCode
  have followed := ((replay_linked (routine := .wrapper) prepared allowed).append branch).append replay
  change out.mem = _ at memory
  have store : ScalarStep (layout c.cpu) site.index curr.mem out.mem := by
    refine ⟨BlsFpMul.ARM64.frameMemory entry, words, ?_, ?_, ?_⟩
    · change FieldWrite _ _ ((Destination site).base (layout c.cpu)) _
      rw [← place.output, memory]
      exact FieldWrite.of_store _ _ _ (rights c place ctxEntry).outputValid
    · intro p outside
      exact (frame_preserved c place p outside).trans (congrArg (fun m : Arm64.Memory => m.cells p) effects.memory)
    · change words.value = BlsFpMul.referenceValue (fieldValue curr.mem ((Left site).base (layout c.cpu))) _
      change words.value = BlsFpMul.referenceValue (fieldValue entry.mem (entry.readReg64 .x1))
        (fieldValue entry.mem (entry.readReg64 .x2)) at numeric
      rw [place.left, place.right, effects.memory] at numeric
      exact numeric
  have finish : Stage c site curr out :=
    ⟨store, ⟨dst.trans (effects.dst.trans pointers.output), src.trans (effects.src.trans pointers.input),
      scalar.trans (effects.scalar.trans pointers.scalar), stack.trans place.stack⟩,
      returned.trans target.2, liveOut, loaded_after_replay scalarPath BlsFpMul.ARM64.allowedCode atEntry,
      context_next c ctxEntry memory store effects.memory.symm⟩
  exact ⟨_, followed, ⟨finish⟩, ⟨_, _, prepared, scalarPath, rfl⟩⟩

end Crypto.BlsFp2MulFp.ARM64
