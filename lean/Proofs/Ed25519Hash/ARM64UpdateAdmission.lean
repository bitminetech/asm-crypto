import Proofs.Ed25519Hash.ARM64InitChild
import Proofs.Ed25519Hash.ARM64UpdateChild

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta InstructionObservation)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint
  stackRegion stackRegion_valid)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Update (updateByteList)
open Crypto.SHA512Update.ARM64
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.SHA512Blocks.ARM64.Caller (OrdinaryABI)
open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.SHA512Block.RISCV64 (wordOffset)

abbrev updateBase (profile : LinkProfile) (base : Word) := base + shaBaseOffset profile + 160#64

structure UpdateLinkMemory (profile : LinkProfile) (base : Word) (s : State) : Prop where
  valid : (shaRegion profile base).Valid
  readable : ∀ p, (shaRegion profile base).Contains p → s.mem.canRead p 1 = true
  update : (program (updateBase profile base)).CodeLoaded s.mem
  blocks : (Crypto.SHA512Block.ARM64.blockProgram (updateBase profile base + 544#64)).CodeLoaded s.mem
  single : s.mem.read64 (updateBase profile base + 2184#64) = 1#64
  table : ∀ i : Fin 80, s.mem.read64 (updateBase profile base + 1480#64 + wordOffset i.val) = roundConstant i

structure UpdateFrame (profile : LinkProfile) (base : Word) (top : BitVec 64) (s : State) : Prop where
  pc : s.pc = updateBase profile base
  live : s.status = .Running
  sp : s.sp = top - 336#64
  context : s.readReg64 .x0 = s.sp
  aligned : top &&& 15#64 = 0#64
  space : 1088 ≤ top.toNat
  separate : (stackRegion top 1088).Disjoint (shaRegion profile base)
  readable : ∀ p, (stackRegion top 1088).Contains p → s.mem.canRead p 1 = true
  writable : ∀ p, (stackRegion top 1088).Contains p → s.mem.canWrite p 1 = true

structure UpdateInput (profile : LinkProfile) (base : Word) (top : BitVec 64) (s : State)
    (message : ByteList) (extent : Nat) : Prop where
  holds : (descriptorRegion s extent).Valid
  extentFits : extent < 2 ^ 64
  aligned : (s.readReg64 .x1).toNat % 8 = 0
  layout : message.WellFormed
  size : message.size ≤ extent
  encoded : EncodedByteList s.mem (s.readReg64 .x1) message
  context : (regionSlice (stackRegion top 1088) 752 200).Disjoint (descriptorRegion s extent)
  scratch : (regionSlice (stackRegion top 1088) 0 752).Disjoint (descriptorRegion s extent)
  readable : ∀ p, (descriptorRegion s extent).Contains p → s.mem.canRead p 1 = true

private theorem update_slices {profile : LinkProfile} {base top : Word} {s : State}
    (f : UpdateFrame profile base top s) :
    initialFrame s = regionSlice (stackRegion top 1088) 0 752 ∧
      initialContext s = regionSlice (stackRegion top 1088) 752 200 ∧
      codeRegion (updateBase profile base) = regionSlice (shaRegion profile base) 160 2192 := by
  constructor
  · change (⟨s.sp - 752#64, 752⟩ : Region) = _
    rw [f.sp, BitVec.sub_sub]
    exact (Crypto.HMACSHA256.stackRegion_slice top 1088 0 752 (by decide)).symm
  constructor
  · change (⟨s.readReg64 .x0, 200⟩ : Region) = _
    rw [f.context, f.sp]
    exact (Crypto.HMACSHA256.stackRegion_slice top 1088 752 200 (by decide)).symm
  · rfl

theorem admitUpdate {profile : LinkProfile} {base top : Word} {s : State} {message : ByteList} {extent : Nat}
    (f : UpdateFrame profile base top s) (sha : UpdateLinkMemory profile base s)
    (input : UpdateInput profile base top s message extent) : CallerMemory (updateBase profile base) s message extent := by
  obtain ⟨frame, ctx, image⟩ := update_slices f
  have valid := stackRegion_valid _ _ f.space
  have frameSubset (p : Word) (hit : (initialFrame s).Contains p) : (stackRegion top 1088).Contains p :=
    regionSlice_inside _ _ _ valid (by decide : 0 + 752 ≤ 1088) p (frame ▸ hit)
  have contextSubset (p : Word) (hit : (initialContext s).Contains p) : (stackRegion top 1088).Contains p :=
    regionSlice_inside _ _ _ valid (by decide : 752 + 200 ≤ 1088) p (ctx ▸ hit)
  have codeSubset (p : Word) (hit : (codeRegion (updateBase profile base)).Contains p) :
      (shaRegion profile base).Contains p :=
    regionSlice_inside _ _ _ sha.valid (by decide : 160 + 2192 ≤ 2352) p (image ▸ hit)
  have spAligned := Crypto.Ed25519.PublicKey.ARM64.subAligned top 336 (by have := f.space; omega)
    (by decide) f.aligned
  have spNat : s.sp.toNat = top.toNat - 336 := by
    rw [f.sp, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 336 ≤ top.toNat; have := f.space; omega))]
    rfl
  have ctxAligned : (s.readReg64 .x0).toNat % 8 = 0 := by
    rw [f.context, f.sp]
    have eq := congrArg BitVec.toNat spAligned
    rw [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at eq
    change (top - 336#64).toNat % 16 = 0 at eq
    omega
  refine ⟨f.pc, f.live, beq_iff_eq.mpr (f.sp.symm ▸ spAligned), by rw [spNat]; have := f.space; omega,
    ctxAligned, input.aligned,
    frame.symm ▸ regionSlice_valid _ _ _ valid (by decide : 0 + 752 ≤ 1088),
    ctx.symm ▸ regionSlice_valid _ _ _ valid (by decide : 752 + 200 ≤ 1088), input.holds, input.extentFits,
    image.symm ▸ regionSlice_valid _ _ _ sha.valid (by decide : 160 + 2192 ≤ 2352),
    input.size, input.layout, input.encoded, ?_, ctx.symm ▸ input.context,
    fun p h => f.separate p ⟨contextSubset p h.1, codeSubset p h.2⟩,
    frame.symm ▸ input.scratch, fun p h => f.separate p ⟨frameSubset p h.1, codeSubset p h.2⟩,
    fun p h => f.readable p (contextSubset p h), fun p h => f.writable p (contextSubset p h),
    fun p h => f.readable p (frameSubset p h), fun p h => f.writable p (frameSubset p h),
    input.readable, fun p h => sha.readable p (codeSubset p h), sha.update, sha.blocks, sha.single, sha.table⟩
  rw [ctx, frame]
  exact fun p h => regionSlices_disjoint _ 0 752 752 200 valid (by decide) (by decide : 752 + 200 ≤ 1088) p h.symm

theorem UpdateLinkMemory.advance {profile : LinkProfile} {base : Word} {s out : State} {events}
    (old : UpdateLinkMemory profile base s) (run : LinkedReplay s events out)
    (cells : ∀ p, (shaRegion profile base).Contains p → out.mem.cells p = s.mem.cells p) :
    UpdateLinkMemory profile base out := by
  have word (off : Nat) (fit : off + 8 ≤ 2352) :
      out.mem.read64 ((shaRegion profile base).base + BitVec.ofNat 64 off) =
        s.mem.read64 ((shaRegion profile base).base + BitVec.ofNat 64 off) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells _ (caller_region_contains_offset _ old.valid _ (by change off + i.val < 2352; have := i.isLt; omega))
  refine ⟨old.valid, fun p h => run.keepsReadable p 1 (old.readable p h),
    run.keepsCode old.update, run.keepsCode old.blocks, ?_, ?_⟩
  · have addr : updateBase profile base + 2184#64 =
        (shaRegion profile base).base + BitVec.ofNat 64 2344 := by
      change base + shaBaseOffset profile + 160#64 + 2184#64 = base + shaBaseOffset profile + 2344#64
      rw [BitVec.add_assoc (base + shaBaseOffset profile)]
      rfl
    rw [addr, word 2344 (by decide), ← addr, old.single]
  · intro i
    have addr : updateBase profile base + 1480#64 + wordOffset i.val =
        (shaRegion profile base).base + BitVec.ofNat 64 (1640 + 8 * i.val) := by
      change base + shaBaseOffset profile + 160#64 + 1480#64 + BitVec.ofNat 64 (8 * i.val) =
        base + shaBaseOffset profile + BitVec.ofNat 64 (1640 + 8 * i.val)
      simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [BitVec.add_assoc (base + shaBaseOffset profile)]
      rfl
    rw [addr, word _ (by have := i.isLt; omega), ← addr, old.table i]

inductive UpdateSite where
  | prefixed | message

def UpdateSite.call : UpdateSite → HashCall
  | .prefixed => .prefix
  | .message => .message

def UpdateSite.nextOffset : UpdateSite → BitVec 64
  | .prefixed => 84
  | .message => 96

structure Updated (profile : LinkProfile) (base top : Word) (site : UpdateSite) (s out : State)
    (events : List InstructionObservation) (message : ByteList) (extent : Nat) where
  path : LinkedReplay s events out
  work : events.length ≤ 18000 * message.bytes.size + 18003
  pc : out.pc = base + site.nextOffset
  stack : out.sp = s.sp
  messagePointer : out.readReg64 .x20 = s.readReg64 .x20
  digestPointer : out.readReg64 .x19 = s.readReg64 .x19
  live : out.status = .Running
  unspilled : Unspilled s out
  value : ∀ (fit : (readInput s.mem s.sp).count.toNat + message.bytes.size < 2 ^ 64),
    StateMatches out.mem s.sp (updateByteList (readInput s.mem s.sp) message fit).2
  outside : ∀ p, ¬(regionSlice (stackRegion top 1088) 0 752).Contains p →
    ¬(regionSlice (stackRegion top 1088) 752 200).Contains p → out.mem.cells p = s.mem.cells p

private theorem handoff_x19 (site : UpdateSite) (profile : LinkProfile) (s : State) :
    (site.call.enter profile s).readReg64 .x19 = s.readReg64 .x19 := by cases site <;> rfl

private theorem handoff_x20 (site : UpdateSite) (profile : LinkProfile) (s : State) :
    (site.call.enter profile s).readReg64 .x20 = s.readReg64 .x20 := by cases site <;> rfl

attribute [local irreducible] HashCall.enter

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem runUpdate (profile : LinkProfile) (base top : Word) (site : UpdateSite) (s : State)
    (message : ByteList) (extent : Nat)
    (pc : s.pc = base + BitVec.ofNat 64 site.call.argumentOffset)
    (loaded : (linkedProgram profile base).CodeLoaded s.mem) (live : s.status = .Running)
    (stack : s.sp = top - 336#64) (align : top &&& 15#64 = 0#64) (space : 1088 ≤ top.toNat)
    (separate : (stackRegion top 1088).Disjoint (shaRegion profile base))
    (readable : ∀ p, (stackRegion top 1088).Contains p → s.mem.canRead p 1 = true)
    (writable : ∀ p, (stackRegion top 1088).Contains p → s.mem.canWrite p 1 = true)
    (code : UpdateLinkMemory profile base s)
    (input : ∀ t : State, t.mem = s.mem → t.readReg64 .x1 = site.call.secondArgument s →
      UpdateInput profile base top t message extent)
    (fit : (readInput s.mem s.sp).count.toNat + message.bytes.size < 2 ^ 64) :
    ∃ out events, Updated profile base top site s out events message extent := by
  obtain ⟨handoff, start, childPC, childSP, childMem, childLive, childLR, childContext, childArgument, handoffCount⟩ :=
    site.call.handoff profile base s pc loaded live
  let child := site.call.enter profile s
  have atUpdate : child.pc = updateBase profile base := by cases site <;> exact childPC
  have f : UpdateFrame profile base top child := ⟨atUpdate, childLive, childSP.trans stack,
    childContext.trans childSP.symm, align, space, separate,
    fun p h => start.keepsReadable p 1 (readable p h), fun p h => start.keepsWritable p 1 (writable p h)⟩
  have advance := code.advance start (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) childMem)
  have admitted := admitUpdate f advance (input child childMem childArgument)
  have childFit : (readInput child.mem (child.readReg64 .x0)).count.toNat + message.bytes.size < 2 ^ 64 := by
    rw [childMem, childContext]
    exact fit
  obtain ⟨out, worked, steps, bound, abi, result, _, outside⟩ := updateChildAdmitted admitted childFit
  have x19 := handoff_x19 site profile s
  have x20 := handoff_x20 site profile s
  have next : child.readReg64 .lr = base + site.nextOffset := by
    rw [childLR, BitVec.add_assoc]
    cases site <;> rfl
  have handoffLength : handoff.length = 3 := by rw [handoffCount]; cases site <;> decide +kernel
  refine ⟨out, handoff ++ worked, ⟨start.append steps, by rw [List.length_append, handoffLength]; omega,
    abi.returnPC.trans next, abi.stack.trans childSP, (abi.saved 3).trans x20, (abi.saved 2).trans x19, abi.live, (handoff_unspilled site.call profile s).trans (fun i _ => abi.saved i), ?_, ?_⟩⟩
  · intro fit
    have sameInput : readInput child.mem (child.readReg64 .x0) = readInput s.mem s.sp := by
      rw [childMem, childContext]
    have replaceInput (a b : Crypto.Reference.SHA512Final.Input) (same : a = b)
        (ha : a.count.toNat + message.bytes.size < 2 ^ 64)
        (hb : b.count.toNat + message.bytes.size < 2 ^ 64) :
        (updateByteList a message ha).2 = (updateByteList b message hb).2 := by
      subst b
      rfl
    have value : (updateByteList (readInput child.mem (child.readReg64 .x0)) message childFit).2 =
        (updateByteList (readInput s.mem s.sp) message fit).2 := replaceInput _ _ sameInput childFit fit
    rw [value, childContext] at result
    exact result
  · intro p scratch ctx
    have slices := update_slices f
    have away : ¬(updateScope (updateBase profile base) child extent).exclusive p := by
      intro hit
      rcases hit with inContext | inFrame
      · exact ctx (slices.2.1 ▸ inContext)
      · exact scratch (slices.1 ▸ inFrame)
    exact (outside p away).trans (congrArg (fun m : Arm64.Memory => m.cells p) childMem)

end Crypto.Ed25519.Hash.ARM64
