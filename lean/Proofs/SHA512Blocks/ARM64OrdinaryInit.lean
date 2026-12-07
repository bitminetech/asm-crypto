import Proofs.SHA512Blocks.ARM64OrdinaryEntry
import Proofs.SHA512Blocks.ARM64SeedWrapper
import Proofs.SHA512Blocks.ARM64UpdatePath
import Proofs.Poly1305.ARM64LinkedPermissions

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add caller_region_contains_offset caller_outside_delta allPerm_true_iff)
open Crypto.Poly1305.ARM64 (Replay localInstruction local_permissions local_keeps_read)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)

theorem subAligned (sp : Word) (n : Nat) (fits : n ≤ sp.toNat) (multiple : n % 16 = 0)
    (aligned : sp &&& 15#64 = 0#64) : (sp - BitVec.ofNat 64 n) &&& 15#64 = 0#64 := by
  have bound : n < 2^64 := Nat.lt_of_le_of_lt fits sp.isLt
  have asNat := congrArg BitVec.toNat aligned
  rw [BitVec.toNat_and, show (15#64).toNat = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at asNat
  have raw : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have usable : BitVec.ofNat 64 n ≤ sp := BitVec.le_def.mpr (by rwa [raw])
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64).toNat = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_sub_of_le usable, raw]
  change (sp.toNat - n) % 16 = 0
  change sp.toNat % 16 = 0 at asNat
  omega

theorem frameAddress (s : Arm64.State) (n : Nat) (fits : n ≤ 1056) :
    s.sp - BitVec.ofNat 64 n = s.sp - 1056#64 + BitVec.ofNat 64 (1056 - n) := by
  have h : (1056#64 : Word) = BitVec.ofNat 64 n + BitVec.ofNat 64 (1056 - n) := by
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le fits]
  rw [h, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem wrapperFrame_fromCaller {base : Word} (call : Invocation base) : SeedFrameGrants call.view := by
  refine ⟨call.caller.stackAligned, ?_, ?_⟩
  · exact subAligned call.view.sp 96 (by have := call.caller.stackSpace; exact Nat.le_trans (by decide) this)
      (by decide) (beq_iff_eq.mp call.caller.stackAligned)
  · intro i
    have bound : 960 + 8 * i.val + 8 ≤ 1056 := by have := i.isLt; omega
    change call.view.mem.canWrite (call.view.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [show call.view.sp - 96#64 = call.memory.frame.base + 960#64 from frameAddress call.view 96 (by decide),
      BitVec.add_assoc, ← show BitVec.ofNat 64 960 = 960#64 from rfl, ← BitVec.ofNat_add]
    exact call.spanWrite _ call.caller.memory.frameValid (fun _ h => .inr h) _ 8 bound

theorem initContext (s : Arm64.State) : (initEntry s).readReg64 .x0 = (initEntry s).sp := by
  have args (t : Arm64.State) :
      let entry := runDecoded [initBranch] (runDecoded wrapperInitArgs t)
      entry.readReg64 .x0 = entry.sp := by
    simp (config := {decide := true}) [initBranch, wrapperInitArgs, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write]
  exact args (wrapperSaved s)

theorem initStack (s : Arm64.State) (grants : SeedFrameGrants s) :
    (initEntry s).sp = s.sp - 304#64 := by
  have effect (t : Arm64.State) : (runDecoded [initBranch] (runDecoded wrapperInitArgs t)).sp = t.sp := rfl
  have saved : (wrapperSaved s).sp = s.sp - 96#64 - 208#64 := (seedFrame_enter .wrapper s grants).stack
  have frame : s.sp - 96#64 - 208#64 = s.sp - 304#64 := by rw [BitVec.sub_sub]; rfl
  exact (effect (wrapperSaved s)).trans (saved.trans frame)

private theorem pathPermission {image : Arm64.Program} {s out : Arm64.State} {ops events}
    (path : Replay image s ops events out) (forms : ops.all localInstruction = true) (p : Word) :
    out.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | @step s _ i _ _ _ _ _ _ ih =>
    rw [List.all_cons, Bool.and_eq_true] at forms
    exact (ih forms.2).trans (local_permissions i forms.1 s p)

private theorem pathReadable {image : Arm64.Program} {s out : Arm64.State} {ops events}
    (path : Replay image s ops events out) (forms : ops.all localInstruction = true)
    (p : Word) (n : Nat) (ready : s.mem.canRead p n = true) : out.mem.canRead p n = true := by
  induction path with
  | nil => exact ready
  | @step s _ i _ _ _ _ _ _ ih =>
    rw [List.all_cons, Bool.and_eq_true] at forms
    exact ih forms.2 (local_keeps_read i forms.1 s p n ready)

structure InitStages (base : Word) (s : Arm64.State) : Prop where
  frame : SeedFrameGrants s
  path : LinkedPath s (initEntry s)
  pc : (initEntry s).pc = base + 112#64
  text : (seedInitProgram (base + 112#64)).CodeLoaded (initEntry s).mem
  running : (initEntry s).status = .Running
  operands : Crypto.SHA512.ARM64.Operands (initEntry s)
  preservesText : ∀ image : Arm64.Program, image.CodeLoaded s.mem → image.CodeLoaded (initEntry s).mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem initStages {base : Word} (call : Invocation base) : InitStages base call.view := by
  let s := call.view
  let init := initEntry s
  have frame := wrapperFrame_fromCaller call
  have entry : s.pc = base := call.caller.entry
  have live : s.status = .Running := call.caller.running
  have wrapperFits : ∀ a : Word, 0 + (wrapper a).code.length ≤ 2352 := by
    intro a
    change 0 + (wrapper 0#64).code.length ≤ 2352
    decide +kernel
  have initFits : ∀ a : Word, 112 + (seedInitProgram a).code.length ≤ 2352 := by
    intro a
    change 112 + (seedInitProgram 0#64).code.length ≤ 2352
    decide +kernel
  have wrapperCode := call.codeSlice (wrapper base) 0 (by change base = base + 0#64; simp)
    (wrapperFits _) call.caller.image.wrapper
  have initCode := call.codeSlice (seedInitProgram (base + 112#64)) 112 rfl
    (initFits _) call.caller.image.init
  have save := seedFrame_enter .wrapper s frame
  have prefixCode := FinalReplay.fragment wrapper_save (by simpa using entry) wrapperCode (save.status.trans live)
  have prefixPC := (wrapperSaved_pc s frame).trans (congrArg (· + 32#64) entry)
  have initArgs := wrapperInitArgs_control (wrapperSaved s)
  have initArgLive := initArgs.2.trans (save.status.trans live)
  have start := prefixCode.trans (FinalReplay.fragment wrapper_init_args prefixPC (prefixCode.keepCode wrapperCode) initArgLive)
  have initSitePC : (wrapperInitSite s).pc = base + 44#64 := stepPosition _ _ _ initArgs.1 prefixPC
  have initStep := checked_branch (off := 44) (by decide) initSitePC wrapper_calls.1 (start.keepCode wrapperCode) initArgLive
  have initJump := branch_effect (wrapperInitSite s) 68#64
  have initPC : (initEntry s).pc = base + 112#64 := stepPosition _ _ _ initJump.target initSitePC
  have initLive := initJump.status.trans initArgLive
  obtain ⟨_, _, front, forms⟩ := start
  have path := (LinkedPath.from front (linkLocal forms)).trans (LinkedPath.from initStep (by decide +kernel))
  have mem : init.mem = (wrapperInitSite s).mem := initJump.memory
  have permissions : init.mem.perm = s.mem.perm := by
    funext p
    rw [mem]
    exact pathPermission front forms p
  have readPreserved (p : Word) (n : Nat) (read : s.mem.canRead p n = true) : init.mem.canRead p n = true := by
    rw [mem]
    exact pathReadable front forms p n read
  have writePreserved (p : Word) (n : Nat) (write : s.mem.canWrite p n = true) : init.mem.canWrite p n = true := by
    unfold Arm64.Memory.canWrite at write ⊢
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j fits
    rw [permissions]
    exact (allPerm_true_iff _ _ _ _).mp write j fits
  have preservesText (image : Arm64.Program) (before : image.CodeLoaded s.mem) : image.CodeLoaded init.mem :=
    mem.symm ▸ keepOtherCode front forms before
  have loaded := preservesText _ initCode
  have address : Crypto.SHA512.ARM64.buffer init = call.memory.frame.base + 752#64 := by
    change init.readReg64 .x0 = _
    rw [show init.readReg64 .x0 = init.sp from initContext s, show init.sp = _ from initStack s frame]
    exact frameAddress s 304 (by decide)
  have pool : Crypto.SHA512.ARM64.pool init = base + 2280#64 := by
    unfold Crypto.SHA512.ARM64.pool
    rw [show init.pc = base + 112#64 from initPC, BitVec.add_assoc]
    rfl
  refine ⟨frame, path, initPC, loaded, initLive, ?_, preservesText⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [pool, BitVec.add_assoc, ← show BitVec.ofNat 64 2280 = 2280#64 from rfl, ← BitVec.ofNat_add]
    exact readPreserved _ 8 (call.spanImageRead (2280 + 8 * i) 8 (by omega) (by omega))
  · intro i hi
    rw [address, BitVec.add_assoc, ← show BitVec.ofNat 64 752 = 752#64 from rfl, ← BitVec.ofNat_add]
    exact writePreserved _ 8 (call.spanWrite _ call.caller.memory.frameValid
      (fun _ h => .inr h) _ 8 (by change 752 + 8 * i + 8 ≤ 1056; omega))
  · intro i hi j
    rw [pool, address, BitVec.add_assoc (base + 2280#64), ← BitVec.ofNat_add]
    let p := base + 2280#64 + BitVec.ofNat 64 (8 * i + j.val)
    have member : call.memory.image.Contains p := by
      unfold p
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 2280 = 2280#64 from rfl, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ call.caller.memory.imageValid _ (by
        change 2280 + (8 * i + j.val) < 2352
        have := j.isLt
        omega)
    let buffer := regionSlice call.memory.frame 752 72
    have fit : 752 + 72 ≤ call.memory.frame.bytes := by change 752 + 72 ≤ 1056; decide
    exact caller_outside_delta buffer (Crypto.HMACSHA256.regionSlice_valid _ 752 72 call.caller.memory.frameValid fit) p
      (fun inside => call.caller.memory.frameImage p
        ⟨regionSlice_inside _ 752 72 call.caller.memory.frameValid fit p inside, member⟩)

end Crypto.SHA512Blocks.ARM64.Caller
