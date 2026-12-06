import Proofs.Ed25519PublicKey.RISCV64SHAExpansionFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

private theorem rootExpansionEntry_memory (s : CPU) :
    (publicKeyExpandEntry s).mem = (publicKeySaved s).mem :=
  expandCall_keepsMemory (publicKeySaved s)

set_option maxHeartbeats 2000000 in
private theorem rootExpansionReturn_memory (s : CPU) :
    (publicKeyExpanded s).mem =
      (runPrune (seedWrapperReturned (expandSeedHashEntry (publicKeyExpandEntry s)))).mem :=
  by
    unfold publicKeyExpanded expandReturned expandAfterPrune expandAfterHash
    exact caller_return_memory 64 _

attribute [local irreducible] publicKeyExpanded publicKeySaved publicKeyExpandEntry seedWrapperReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rootExpansionPrologue_keepsSaveCells (s : CPU) (i : Fin 13) (j : Fin 8) :
    let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    (expandSave (publicKeyExpandEntry s)).mem.cells p = (publicKeySaved s).mem.cells p := by
  let expand := publicKeyExpandEntry s
  let frame := s.reg 2#5 - 1664#64
  let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
  have away : 104 ≤ (p - savedBase expand).toNat := by
    change 104 ≤ (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val - savedBase (publicKeyExpandEntry s)).toNat
    rw [expandSaved_base, rootSaved_base]
    change 104 ≤ (frame + 1552#64 + wordOffset i.val + BitVec.ofNat 64 j.val - (frame + 1248#64)).toNat
    have relative : frame + 1552#64 + wordOffset i.val + BitVec.ofNat 64 j.val - (frame + 1248#64) =
        1552#64 + (wordOffset i.val + BitVec.ofNat 64 j.val) - 1248#64 := by
      apply BitVec.sub_eq_iff_eq_add.mpr
      calc
        frame + 1552#64 + wordOffset i.val + BitVec.ofNat 64 j.val =
            (1552#64 + (wordOffset i.val + BitVec.ofNat 64 j.val)) + frame := by ac_rfl
        _ = ((1552#64 + (wordOffset i.val + BitVec.ofNat 64 j.val) - 1248#64) + 1248#64) + frame := by
          rw [BitVec.sub_add_cancel]
        _ = _ := by ac_rfl
    rw [relative]
    exact (show ∀ (i : Fin 13) (j : Fin 8),
      104 ≤ (1552#64 + (wordOffset i.val + BitVec.ofNat 64 j.val) - 1248#64).toNat by decide +kernel) i j
  have saves : (expandSave expand).mem =
      Crypto.HMACSHA256.ARM64.writeWords expand.mem (savedBase expand)
        (fun k => expand.reg (Crypto.HMACSHA256.RISCV64.frameSlot k).register) 13 :=
    (caller_enter_execution expand 64).2.2
  have keep := writeWords_outside expand.mem (savedBase expand)
    (fun k => expand.reg (Crypto.HMACSHA256.RISCV64.frameSlot k).register) 13 p away
  exact (congrArg (fun mem => mem.cells p) saves).trans
    (keep.trans (congrArg (fun mem => mem.cells p) (rootExpansionEntry_memory s)))


private theorem composeExpansionCells (p : Addr) (start saved pruned returned : CPU)
    (before : saved.mem.cells p = start.mem.cells p)
    (body : pruned.mem.cells p = saved.mem.cells p) (ret : returned.mem = pruned.mem) :
    returned.mem.cells p = start.mem.cells p :=
  (congrArg (fun mem => mem.cells p) ret).trans (body.trans before)

structure ExpansionWrapperFrame (s : CPU) (seed : Vector UInt8 32) : Prop where
  imageInput : ExpandSeedPlacement (expandSave (publicKeyExpandEntry s)) seed
  context : seedWrapperContext (expandSeedHashEntry (publicKeyExpandEntry s)) =
    (s.reg 2#5 - 1664#64) + 864#64
  destination : (expandSeedHashEntry (publicKeyExpandEntry s)).reg 11#5 =
    seedWrapperContext (expandSeedHashEntry (publicKeyExpandEntry s)) + 496#64
  pruneAddress : (seedWrapperReturned (expandSeedHashEntry (publicKeyExpandEntry s))).reg 8#5 =
    (s.reg 2#5 - 1664#64) + 1360#64
  stack : (expandSave (publicKeyExpandEntry s)).reg 2#5 = (s.reg 2#5 - 1664#64) + 1184#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rootExpansionWrapperFrame {s : CPU} {seed : Vector UInt8 32}
    (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (wrapped : CallerSHAWrapper s (expandSeedHashEntry (publicKeyExpandEntry s)) seed) :
    ExpansionWrapperFrame s seed := by
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  let ready := seedWrapperReturned sha
  let frame : Addr := s.reg 2#5 - 1664#64
  have input := publicKeyExpand_seedInput s seed geometry bytes
  have view : ExpandHashEntryView (expandSave expand) sha seed := expandHashEntry_effect _ seed input
  have shaStack : sha.reg 2#5 = frame + 1184#64 := view.stack.trans ((enter_stack expand 64).trans (expandEntry_frame s))
  have ctx : seedWrapperContext sha = frame + 864#64 := by
    unfold seedWrapperContext reservedStack
    rw [shaStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have expandOut : expand.reg 10#5 = frame + 1360#64 := by
    rw [show expand.reg 10#5 = _ from (publicKeyExpand_callArgs s).2.1, reservedStack]
    simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have destination : sha.reg 11#5 = frame + 1360#64 :=
    view.dest.trans ((enter_keeps expand 64 10#5 (by decide)).trans expandOut)
  have dst : sha.reg 11#5 = seedWrapperContext sha + 496#64 := by
    rw [destination, ctx, BitVec.add_assoc]
    rfl
  have link : sha.reg 1#5 = expand.pc + 78#64 := by
    rw [view.link, show (expandSave expand).pc = _ from (caller_enter_execution expand 64).2.1, BitVec.add_assoc]
    rfl
  have even : (sha.reg 1#5).toNat % 2 = 0 := by
    rw [link]
    exact forwardEven expand.pc 78 (publicKeyExpandPrefix_fromCaller s call.expand).aligned (by decide)
  have wrapper := seedWrapper_abi sha seed wrapped.input (seedWrapper_savedFromGeometry sha seed wrapped.input dst even)
  have output : ready.reg 8#5 = frame + 1360#64 :=
    (wrapper.2 ⟨1, by decide⟩).trans (view.savedDst.trans ((enter_keeps expand 64 10#5 (by decide)).trans expandOut))
  exact ⟨input, ctx, dst, output, (enter_stack expand 64).trans (expandEntry_frame s)⟩

set_option maxRecDepth 8192 in
private theorem rootExpansionBeforeHash_keepsSaveCells {s : CPU} {seed : Vector UInt8 32}
    (facts : ExpansionWrapperFrame s seed) (p : Addr)
    (header : 24 ≤ (p - (expandSave (publicKeyExpandEntry s)).reg 2#5).toNat)
    (copy : 32 ≤ (p - ((expandSave (publicKeyExpandEntry s)).reg 2#5 + 24#64)).toNat) :
    (expandSeedHashEntry (publicKeyExpandEntry s)).mem.cells p =
      (expandSave (publicKeyExpandEntry s)).mem.cells p :=
  expandHashEntry_outside _ seed facts.imageInput p header copy

attribute [local irreducible] expandSeedHashEntry expandSave runPrune

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rootExpansionBody_keepsSaveCells {s : CPU} {seed : Vector UInt8 32}
    (facts : ExpansionWrapperFrame s seed)
    (wrapper : SeedWrapperCallInputs (expandSeedHashEntry (publicKeyExpandEntry s)) seed)
    (prior : ∀ p : Addr, 24 ≤ (p - (expandSave (publicKeyExpandEntry s)).reg 2#5).toNat →
      32 ≤ (p - ((expandSave (publicKeyExpandEntry s)).reg 2#5 + 24#64)).toNat →
      (expandSeedHashEntry (publicKeyExpandEntry s)).mem.cells p =
        (expandSave (publicKeyExpandEntry s)).mem.cells p)
    (i : Fin 13) (j : Fin 8) :
    let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    (runPrune (seedWrapperReturned (expandSeedHashEntry (publicKeyExpandEntry s)))).mem.cells p =
      (expandSave (publicKeyExpandEntry s)).mem.cells p := by
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  let ready := seedWrapperReturned sha
  let frame := s.reg 2#5 - 1664#64
  let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
  have rootBase : savedBase s = seedWrapperContext sha + wrapperSaveSlotOffset true := by
    rw [show seedWrapperContext sha = _ from facts.context, rootSaved_base, BitVec.add_assoc]
    rfl
  exact expansionFrameByte true expand sha frame (savedBase s) seed wrapper facts.destination
    facts.context facts.pruneAddress rootBase facts.stack prior i j

private theorem rootExpansionReturnCell (s : CPU) (p : Addr) :
    (publicKeyExpanded s).mem.cells p =
      (runPrune (seedWrapperReturned (expandSeedHashEntry (publicKeyExpandEntry s)))).mem.cells p :=
  congrArg (fun (m : Arm64.Memory) => m.cells p) (rootExpansionReturn_memory s)

private theorem rootExpansionThroughPrune (s : CPU) (p : Addr)
    (body : (runPrune (seedWrapperReturned (expandSeedHashEntry (publicKeyExpandEntry s)))).mem.cells p =
      (expandSave (publicKeyExpandEntry s)).mem.cells p)
    (start : (expandSave (publicKeyExpandEntry s)).mem.cells p = (publicKeySaved s).mem.cells p) :
    (runPrune (seedWrapperReturned (expandSeedHashEntry (publicKeyExpandEntry s)))).mem.cells p =
      (publicKeySaved s).mem.cells p :=
  body.trans start

private theorem rootExpansionWithReturn (s : CPU) (p : Addr)
    (body : (runPrune (seedWrapperReturned (expandSeedHashEntry (publicKeyExpandEntry s)))).mem.cells p =
      (publicKeySaved s).mem.cells p) :
    (publicKeyExpanded s).mem.cells p = (publicKeySaved s).mem.cells p :=
  (rootExpansionReturnCell s p).trans body

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem rootExpansion_prunedSaveCellsFromFacts {s : CPU} {seed : Vector UInt8 32}
    (facts : ExpansionWrapperFrame s seed)
    (wrapper : SeedWrapperCallInputs (expandSeedHashEntry (publicKeyExpandEntry s)) seed)
    (i : Fin 13) (j : Fin 8) :
    let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    (runPrune (seedWrapperReturned (expandSeedHashEntry (publicKeyExpandEntry s)))).mem.cells p =
      (expandSave (publicKeyExpandEntry s)).mem.cells p :=
  rootExpansionBody_keepsSaveCells (s := s) (seed := seed) facts wrapper
    (rootExpansionBeforeHash_keepsSaveCells (s := s) (seed := seed) facts) i j

theorem rootExpansionCellPaths (s : CPU) (p : Addr)
    (body : (runPrune (seedWrapperReturned (expandSeedHashEntry (publicKeyExpandEntry s)))).mem.cells p =
      (expandSave (publicKeyExpandEntry s)).mem.cells p)
    (start : (expandSave (publicKeyExpandEntry s)).mem.cells p = (publicKeySaved s).mem.cells p) :
    (publicKeyExpanded s).mem.cells p = (publicKeySaved s).mem.cells p :=
  rootExpansionWithReturn s p (rootExpansionThroughPrune s p body start)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem callerExpansion_bodyFromCaller {s : CPU} {seed : Vector UInt8 32}
    (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (wrapped : CallerSHAWrapper s (expandSeedHashEntry (publicKeyExpandEntry s)) seed)
    (i : Fin 13) (j : Fin 8) :
    let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    (runPrune (seedWrapperReturned (expandSeedHashEntry (publicKeyExpandEntry s)))).mem.cells p =
      (expandSave (publicKeyExpandEntry s)).mem.cells p := by
  have facts : ExpansionWrapperFrame s seed :=
    rootExpansionWrapperFrame (s := s) (seed := seed) call geometry bytes wrapped
  have wrapper : SeedWrapperCallInputs (expandSeedHashEntry (publicKeyExpandEntry s)) seed := wrapped.input
  exact rootExpansion_prunedSaveCellsFromFacts (s := s) (seed := seed) facts wrapper i j

end Crypto.Ed25519.PublicKey.RISCV64
