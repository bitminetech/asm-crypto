import Proofs.BlsFp2Square.ARMDispatch

namespace Crypto.BlsFp2Square.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFp2Mul (fieldValue fieldRegion read_field_agree)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_perm writeWords_canRead)

def ImagesLoaded (base : Word) (state : Arm64.State) := ∀ image : Image, (image.program base).CodeLoaded state.mem

def resultState (site : Site) (curr : Arm64.State) := runDecoded (leafCode site.op) (entered site curr)

theorem op_image_same (op : Operation) : operationImage op = opImage op := by cases op <;> rfl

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

private theorem pool_outside {base : Word} (c : LocalInvocation base) (site : Site) (p : Word)
    (within : (constants base).Contains p) :
    ¬(layout c.cpu).leafSpill.Contains p ∧
      ¬(fieldRegion ((layout c.cpu).resolve site.arguments.result)).Contains p := by
  refine ⟨fun h => c.stackPool p ⟨spill_inside c p h, within⟩, ?_⟩
  rw [(actual_windows (layout c.cpu) site).1]
  intro h
  have reaches := field_in_scope c (Destination site) p h
  cases site
  · exact c.stackPool p ⟨scratch_inside c p reaches, within⟩
  · exact c.stackPool p ⟨scratch_inside c p reaches, within⟩
  · exact c.stackPool p ⟨scratch_inside c p reaches, within⟩
  · exact c.outputPool p ⟨reaches, within⟩
  · exact c.outputPool p ⟨reaches, within⟩

private theorem native_readable {op : Operation} {entry out : Arm64.State} (h : NativeScalar op entry out)
    (p : Word) (n : Nat) (read : entry.mem.canRead p n = true) :
    out.mem.canRead p n = true := by
  rw [h.memory, Crypto.BlsFpNeg.ARM64.writeWords]
  apply writeWords_canRead
  cases op
  · exact read
  · exact read
  · exact writeWords_canRead _ _ _ _ _ _ read

private theorem native_perms {op : Operation} {entry out : Arm64.State} (h : NativeScalar op entry out)
    (p : Word) : out.mem.perm p = entry.mem.perm p := by
  rw [h.memory, Crypto.BlsFpNeg.ARM64.writeWords, writeWords_perm]
  cases op
  · rfl
  · rfl
  · exact writeWords_perm _ _ _ _ _

private theorem context_next {base : Word} (c : LocalInvocation base) {site : Site} {curr entry out : Arm64.State}
    (context : Context base c.cpu entry) (scalar : NativeScalar site.op entry out)
    (stores : ScalarStep site (layout c.cpu) curr.mem out.mem) (same : curr.mem = entry.mem) :
    Context base c.cpu out := by
  have keeps (p : Word) (inPool : (constants base).Contains p) : out.mem.cells p = entry.mem.cells p := by
    have secure := pool_outside c site p inPool
    exact (stores.writes.outside p secure.2).trans
      ((stores.spill p secure.1).trans (congrArg (fun mem : Arm64.Memory => mem.cells p) same))
  have words : (fieldRegion (constants base).base).Valid := by
    have h := c.poolValid
    change (constants base).base.toNat + 56 ≤ 2^64 at h
    change (constants base).base.toNat + 48 ≤ 2^64
    omega
  refine ⟨fun p => (native_perms scalar p).trans (context.permissions p),
      fun p n r => native_readable scalar p n (context.readable p n r), ?_, ?_⟩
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

structure Stage {base : Word} (c : LocalInvocation base) (site : Site) (s t : Arm64.State) where
  scalar : ScalarStep site (layout c.cpu) s.mem t.mem
  pointers : Pointers c.cpu t
  pc : t.pc = base + BitVec.ofNat 64 (site.armOffset + 4)
  live : t.status = .Running
  loaded : ImagesLoaded base t
  context : Context base c.cpu t

structure SiteRun (base : Word) (site : Site) (curr : Arm64.State) (events : List InstructionObservation) : Prop where
  spec : ∃ head tail,
    Replay (Image.wrapper.program base) curr (arguments site) head (stateArgs site curr) ∧
    Replay ((opImage site.op).program base) (entered site curr) (leafCode site.op) tail (resultState site curr) ∧
    events = (head ++ [instructionObservation (call site) (stateArgs site curr)]) ++ tail

set_option maxRecDepth 19000 in
set_option maxHeartbeats 7000000 in
theorem one_stage {base : Word} (c : LocalInvocation base) {curr : Arm64.State} (site : Site)
    (pointers : Pointers c.cpu curr) (pc : curr.pc = base + BitVec.ofNat 64 (setupOffset site))
    (live : curr.status = .Running) (loaded : ImagesLoaded base curr) (ctx : Context base c.cpu curr)
    (left : fieldValue curr.mem ((layout c.cpu).resolve site.arguments.left) < modulus)
    (right : fieldValue curr.mem ((layout c.cpu).resolve site.arguments.right) < modulus) :
    ∃ events, LinkedExecution base curr events (resultState site curr) ∧
      Nonempty (Stage c site curr (resultState site curr)) ∧ SiteRun base site curr events := by
  let entry := entered site curr
  let out := resultState site curr
  have effects := enter_effect site curr
  have target := call_link base site pc
  have slots := actual_windows (layout c.cpu) site
  have entryLive : entry.status = .Running := effects.live.trans live
  have place : CallState base c.cpu entry site :=
    ⟨target.1.trans (call_target _ _), effects.output.trans ((pointers.resolve _).trans slots.1),
      effects.left.trans ((pointers.resolve _).trans slots.2.1),
      effects.right.trans ((pointers.resolve _).trans slots.2.2), effects.sp.trans pointers.scratch⟩
  have leftBound : fieldValue entry.mem (entry.readReg64 .x1) < modulus := by
    rw [effects.memory, effects.left, pointers.resolve]
    exact left
  have rightBound : fieldValue entry.mem (entry.readReg64 .x2) < modulus := by
    rw [effects.memory, effects.right, pointers.resolve]
    exact right
  have ctxEntry : Context base c.cpu entry := by
    constructor
    · intro p; rw [effects.memory]; exact ctx.permissions p
    · intro p n allowed; rw [effects.memory]; exact ctx.readable p n allowed
    · rw [effects.memory]; exact ctx.modulus
    · rw [effects.memory]; exact ctx.inverse
  obtain ⟨numeric, spill⟩ := scalar_dispatch c place ctxEntry leftBound rightBound
  have liveOut : out.status = .Running := numeric.live.trans entryLive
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
  have whereAt : entry.pc = ((opImage site.op).program base).base := by
    rw [← op_image_same]
    exact target.1
  obtain ⟨tail, scalarPath, replay⟩ := replay_leaf site.op whereAt (atEntry (opImage site.op)) liveOut
  have followed := ((replay_linked (routine := .wrapper) prepared allowed).append branch).append replay
  have store : ScalarStep site (layout c.cpu) curr.mem out.mem := by
    refine ⟨backing site.op entry, numeric.word, ?_, ?_, ?_⟩
    · rw [slots.1, ← place.output]
      exact numeric.stored
    · intro p outside
      exact (spill p outside).trans (congrArg (fun m : Arm64.Memory => m.cells p) effects.memory)
    · have value := numeric.numeric
      rw [effects.memory, effects.left, effects.right, pointers.resolve, pointers.resolve] at value
      exact value
  have finish : Stage c site curr out :=
    ⟨store, ⟨numeric.outReg.trans (effects.dst.trans pointers.output),
      numeric.inReg.trans (effects.src.trans pointers.input), numeric.sp.trans place.stack⟩,
      numeric.pc.trans target.2, liveOut, loaded_after_replay scalarPath (checkStraightLine_permitted (checked_leaf _)) atEntry,
      context_next c ctxEntry numeric store effects.memory.symm⟩
  exact ⟨_, followed, ⟨finish⟩, ⟨_, _, prepared, scalarPath, rfl⟩⟩

end Crypto.BlsFp2Square.ARM64
