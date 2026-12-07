import Proofs.SHA512Final.X86Length
import Proofs.SHA512Blocks.X86OrdinaryFinalEmit

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.X86_64 (MachineSeedPath finalEmitCode)
open Crypto.SHA512OneShot.X86_64 (length_keepsReg)
open Crypto.SHA512Blocks.X86_64 (addresses frame returned CompressorResult snapshot argumentBlocks)
open Crypto.SHA512Blocks.X86_64.Caller (SHAEmitMemory seedSHAEmit_fromMemory RepairedFinalAccess RepairedFinalPath
  digestCore pathKeepsByte callReadOnly)
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.X86_64.FieldReplay (loaded)

def digest (s : Cpu) : Region := ⟨s.regs.get .rsi, 64⟩

structure DigestEntry (base : Val) (authority : Authority) (s : Cpu) (input : Input) : Prop
    extends BorrowEntry base authority s input where
  digestValid : (digest s).Valid
  digestWrite : ∀ p, (digest s).Contains p → canonical p = true ∧ authority.writable p
  digestContext : (digest s).Disjoint (context s)
  digestStack : (digest s).Disjoint (stack s)
  digestImage : (digest s).Disjoint (blockImage base)

def digestSite (s : Cpu) (input : Input) := returned 1 (lastEntry s input)
def emitted (s : Cpu) (input : Input) := run finalEmitCode (digestSite s input)

structure DigestReadyAt (base : Val) (authority : Authority) (s back : Cpu) : Prop where
  emission : RepairedFinalAccess base authority back finalEmitCode
  loaded : loaded final base back
  live : back.ms = none
  pc : back.rip = base + 168#64
  stack : back.regs.get .rsp = s.regs.get .rsp - 56#64
  state : back.regs.get .rbx = s.regs.get .rdi
  output : back.regs.get .rbp = s.regs.get .rsi
  image : ∀ p, (blockImage base).Contains p → back.mem.read p = s.mem.read p

abbrev DigestReady (base : Val) (authority : Authority) (s : Cpu) (input : Input) :=
  DigestReadyAt base authority s (digestSite s input)

private theorem popLink (sp : Val) : sp - 64#64 + 8#64 = sp - 56#64 := by bv_omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
private theorem digest_ready_from_blocks {base authority s stage back input} (entry : DigestEntry base authority s input)
    (placed : FinalDigestDispatch base authority s stage false)
    (sub : Crypto.SHA512Blocks.X86_64.Subcall (digestCore false stage) 1#64)
    (result : CompressorResult (digestCore false stage) back (argumentBlocks (snapshot (digestCore false stage) 1#64)))
    (atState : stage.regs.get .rbx = s.regs.get .rdi)
    (atOutput : stage.regs.get .rbp = s.regs.get .rsi)
    (stageImage : ∀ p, (blockImage base).Contains p → stage.mem.read p = s.mem.read p) :
    DigestReadyAt base authority s back := by
  let core := digestCore false stage
  have stack : back.regs.get .rsp = s.regs.get .rsp - 56#64 :=
    result.stack.trans ((congrArg (· + 8#64) placed.geometry.stack).trans (popLink _))
  have state : back.regs.get .rbx = s.regs.get .rdi :=
    (result.saved 0).trans ((placed.preserved .rbx (by simp)).trans atState)
  have target : back.regs.get .rbp = s.regs.get .rsi :=
    (result.saved 1).trans ((placed.preserved .rbp (by simp)).trans atOutput)
  have pc : back.rip = base + 168#64 := result.cursor.trans placed.ret
  have image (p : Val) (inside : (blockImage base).Contains p) : back.mem.read p = s.mem.read p := by
    have frameApart : ¬(frame core).Contains p := fun h =>
      entry.frameImage p ⟨regionSlice_inside _ 0 696 entry.stackValid
        (by change 0 + 696 ≤ 760; decide) p (blocksFrameAt s core placed.geometry ▸ h), inside⟩
    have hashApart : ¬(addresses core).hashRegion.Contains p := fun h =>
      entry.stateImage p ⟨regionSlice_inside _ 0 64 entry.contextValid
        (by change 0 + 64 ≤ 200; decide) p (blocksChainAt s core placed.geometry ▸ h), inside⟩
    have geom := sub.entry.geometry
    have frameGap := caller_outside_delta _ geom.frameValid p frameApart
    have hashGap := caller_outside_delta _ geom.hashValid p hashApart
    have noWrite := entry.imageImmutable p inside
    have returnedByte : back.mem.read p = core.mem.read p := result.outside p frameGap hashGap
    have front := (MachineSeedPath.fragment placed.buffers).trans (MachineSeedPath.fragment placed.countArgs)
    have longer := pathKeepsByte front p noWrite
    exact returnedByte.trans ((callReadOnly placed.call p noWrite).trans (longer.trans (stageImage p inside)))
  have text : loaded final base back := by
    intro i within
    have width : Crypto.Keccak256.byteLength final ≤ 2064 := by decide +kernel
    have here := caller_region_contains_offset (blockImage base) entry.imageValid i (by change i < 2064; omega)
    exact (congrArg UInt8.ofBitVec (image _ here)).trans (entry.text i within)
  have permit : SHAEmitMemory base authority back := by
    refine ⟨pc, result.live, text, entry.code, ?_, ?_⟩
    · intro j fit
      rw [state]
      exact entry.contextRead _ (caller_region_contains_offset _ entry.contextValid _
        (by change j < 200; omega))
    · intro j fit
      rw [target]
      exact entry.digestWrite _ (caller_region_contains_offset _ entry.digestValid _ fit)
  exact ⟨seedSHAEmit_fromMemory permit, text, result.live, pc, stack, state, target, image⟩

private theorem digest_stage_state {base authority s input} (entry : BorrowEntry base authority s input) :
    (Crypto.SHA512Blocks.X86_64.Caller.lengthWords (lengthReady s input)).regs.get .rbx = s.regs.get .rdi := by
  let ready := lengthReady s input
  have before := length_ready entry
  have count := (congrArg (fun p : Val => ready.mem.readSize .q (p + 64#64)) before.state).trans before.count
  exact (length_keepsReg ready before.live input.count count .rbx (by decide) (by decide)).trans before.state

private theorem digest_stage_image {base authority s input} (entry : BorrowEntry base authority s input)
    (p : Val) (inside : (blockImage base).Contains p) :
    (Crypto.SHA512Blocks.X86_64.Caller.lengthWords (lengthReady s input)).mem.read p = s.mem.read p :=
  (pathKeepsByte (MachineSeedPath.fragment (last_dispatch entry).encoding) p (entry.imageImmutable p inside)).trans
    ((length_ready entry).image p inside)

set_option maxRecDepth 8192 in
theorem digest_ready {base authority s input} (entry : DigestEntry base authority s input) :
    DigestReady base authority s input :=
  @digest_ready_from_blocks base authority s (Crypto.SHA512Blocks.X86_64.Caller.lengthWords (lengthReady s input))
    (digestSite s input) input entry (last_dispatch entry.toBorrowEntry).placed
    (last_dispatch entry.toBorrowEntry).borrow (last_dispatch entry.toBorrowEntry).borrow.result
    (digest_stage_state entry.toBorrowEntry) (last_dispatch entry.toBorrowEntry).digestArg
    (digest_stage_image entry.toBorrowEntry)

end Crypto.SHA512Final.X86_64
