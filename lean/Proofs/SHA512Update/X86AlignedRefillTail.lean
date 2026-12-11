import Proofs.SHA512Update.X86FocusedReplay
import Proofs.SHA512Update.X86AlignedRefillAdmission

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.SHA512Blocks.X86_64 (returned)
open Crypto.SHA512Blocks.X86_64.Caller (tailReturned tailCopied RepairedUpdateAccess skipRefill skipBlocks)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64.FieldReplay (loaded)

def refillDirectCount (s : Cpu) := refillRemaining s >>> 7
def refillDirectBytes (s : Cpu) := 128 * (refillDirectCount s).toNat
def refillResidual (s : Cpu) := (refillRemaining s).toNat % 128

theorem refillDirectCount_nat (s : Cpu) : (refillDirectCount s).toNat = (refillRemaining s).toNat / 128 := by
  rw [refillDirectCount, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem refillDirectBytes_val (s : Cpu) : refillDirectCount s <<< 7 = BitVec.ofNat 64 (refillDirectBytes s) := by
  apply BitVec.eq_of_toNat_eq
  rw [show refillDirectBytes s = 128 * ((refillRemaining s).toNat / 128) by rw [refillDirectBytes, refillDirectCount_nat],
    refillDirectCount, Crypto.SHA512Update.ARM64.shifted_blocks, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := (refillRemaining s).isLt
  omega

theorem refillLength_partition (s : Cpu) :
    refillCount s + refillDirectBytes s + refillResidual s = (updateLengthWord s).toNat := by
  have fit : refillCount s ≤ (updateLengthWord s).toNat := Nat.min_le_left _ _
  rw [refillDirectBytes, refillDirectCount_nat, refillResidual, refillRemaining_nat]
  omega

def refillDirectCore (s : Cpu) := directTarget (refillBlockGate s (refillCount s))
def refillDirectEnd (s : Cpu) := returned (refillDirectCount s).toNat (refillDirectCore s)

theorem CallerMemory.refill_gate_preserved {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (g : AlignedRefillGate base rights s)
    (p : Val) (noCtx : ¬ (contextRegion s).Contains p) (noFrame : ¬ (frameRegion s).Contains p) :
    (refillBlockGate s (refillCount s)).mem.read p = s.mem.read p := by
  obtain ⟨df, _, _⟩ := caller.refill_context_geometry
  rw [g.memory]
  exact (g.advance.preserves p (fun h => noCtx (regionSlice_inside _ _ _ caller.contextValid df p h))
    (fun h => noFrame (regionSlice_inside _ _ _ caller.frameValid (by change 720 ≤ 768; decide) p h))
    (fun h => noCtx (regionSlice_inside _ _ _ caller.contextValid (by change 64 ≤ 200; decide) p h))).trans
    (described_bytes caller.opening p (caller.save_away p noFrame) (caller.count_away p noCtx))

theorem CallerMemory.aligned_refill_direct {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (g : AlignedRefillGate base rights s)
    (aligned : ((afterSkip s).regs.get .rbp + BitVec.ofNat 64 (refillCount s)) &&& 7#64 = 0#64)
    (alive : (afterSkip s).regs.get .rbp = s.regs.get .rsi + updateOffsetWord s)
    (nonzero : refillDirectCount s ≠ 0#64) :
    DirectAdmission base rights s (refillBlockGate s (refillCount s)) := by
  let t := refillBlockGate s (refillCount s)
  have pc : t.rip = base + 150#64 := g.pc.trans (congrArg (base + ·) (if_neg nonzero))
  have src : t.regs.get .rbp = s.regs.get .rsi + BitVec.ofNat 64 (message.offset + refillCount s) := by
    rw [show t.regs.get .rbp = _ from g.source, caller.offsetWord, BitVec.add_assoc, ← BitVec.ofNat_add]
  have alignment : (t.regs.get .rbp).toNat % 8 = 0 := by
    rw [show t.regs.get .rbp = _ from g.source, ← alive]
    have same := congrArg BitVec.toNat aligned
    rw [BitVec.toNat_and, show (7#64).toNat = 2^3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at same
    exact same
  have fit : refillCount s + 128 * (t.regs.get .rdx).toNat ≤ message.bytes.size := by
    rw [show t.regs.get .rdx = refillDirectCount s from g.count, ← caller.payload_count]
    have h := refillLength_partition s
    unfold refillDirectBytes at h
    omega
  exact caller.direct_admission t (refillCount s) pc g.live g.text g.stack g.context src alignment fit
    (fun p inside => caller.refill_gate_preserved g p (fun h => caller.contextCode p ⟨h, inside⟩)
      (fun h => caller.frameCode p ⟨h, inside⟩))

theorem CallerMemory.refill_destination_inside {base rights s message extent}
    (caller : CallerMemory base rights s message extent) {p : Val} (inside : (refillDestinationRegion s).Contains p) :
    (bufferRegion s).Contains p := by
  have fit : fillCount s + refillCount s ≤ (bufferRegion s).bytes := by
    change fillCount s + refillCount s ≤ 128
    have := Nat.min_le_right (updateLengthWord s).toNat (128 - fillCount s)
    have : fillCount s < 128 := fillCount_mod s ▸ Nat.mod_lt _ (by decide)
    unfold refillCount
    omega
  have same : regionSlice (bufferRegion s) (fillCount s) (refillCount s) = refillDestinationRegion s := by
    simp only [bufferRegion, refillDestinationRegion, regionSlice, BitVec.add_assoc, BitVec.ofNat_add]
  exact regionSlice_inside _ _ _ (buffer_region_valid caller) fit p (same.symm ▸ inside)

theorem CallerMemory.refill_tail_site {base rights s message extent stage start}
    (caller : CallerMemory base rights s message extent)
    (pc : stage.rip = base + 178#64) (live : stage.ms = none) (text : loaded update base stage)
    (sp : stage.regs.get .rsp = s.regs.get .rsp - 56#64) (ctx : stage.regs.get .rbx = s.regs.get .rdi)
    (src : stage.regs.get .rbp = s.regs.get .rsi + BitVec.ofNat 64 (message.offset + start))
    (length : (stage.regs.get .r12).toNat % 128 = refillResidual s) (fits : start + refillResidual s ≤ message.bytes.size)
    (preserves : ∀ p, ¬ (bufferRegion s).Contains p →
      ¬ (regionSlice (frameRegion s) 8 712).Contains p → ¬ (regionSlice (contextRegion s) 0 64).Contains p →
      stage.mem.read p = (described s).mem.read p) :
    TailSite base s stage message start (refillResidual s) := by
  have hf : 0 + 64 ≤ (contextRegion s).bytes := by change 64 ≤ 200; decide
  have ff : 8 + 712 ≤ (frameRegion s).bytes := by change 720 ≤ 768; decide
  have sf : 720 + 48 ≤ (frameRegion s).bytes := by change 768 ≤ 768; decide
  refine ⟨pc, live, text, sp, ctx, src, fits, Nat.mod_lt _ (by decide),
    by rw [residual_mask, length], ?_, ?_⟩
  · rw [← caller.described_link]
    apply read_qword
    intro j
    let p := s.regs.get .rsp + BitVec.ofNat 64 j.val
    have inside := caller_region_contains_offset _ caller.linkValid j.val j.isLt
    have noCtx : ¬ (contextRegion s).Contains p := fun h => caller.contextLink p ⟨h, inside⟩
    exact preserves p (fun h => noCtx (caller.buffer_region_inside h))
      (fun h => caller.frameLink p ⟨regionSlice_inside _ _ _ caller.frameValid ff p h, inside⟩)
      (fun h => noCtx (regionSlice_inside _ _ _ caller.contextValid hf p h))
  · intro i
    change stage.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = _
    rw [← caller.described_saved i]
    apply read_qword
    intro j
    let p := savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val
    have inside : (regionSlice (frameRegion s) 720 48).Contains p := by
      change (regionSlice (frameRegion s) 720 48).Contains (savedBase s + _ + _)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact save_slice s ▸ caller_region_contains_offset _ (save_slice s ▸ regionSlice_valid _ _ _ caller.frameValid sf) _
        (by change savedOffset i + j.val < 48; unfold savedOffset; have := i.isLt; have := j.isLt; omega)
    have noCtx : ¬ (contextRegion s).Contains p := fun h =>
      caller.contextFrame p ⟨h, regionSlice_inside _ _ _ caller.frameValid sf p inside⟩
    exact preserves p (fun h => noCtx (caller.buffer_region_inside h))
      (fun h => regionSlices_disjoint _ _ _ _ _ caller.frameValid (by decide : 8 + 712 ≤ 720) sf p ⟨h, inside⟩)
      (fun h => noCtx (regionSlice_inside _ _ _ caller.contextValid hf p h))


theorem refillDirect_short {s : Cpu} (short : refillDirectCount s = 0#64) : refillDirectBytes s = 0 := by
  simp [refillDirectBytes, short]

theorem CallerMemory.aligned_short_site {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (g : AlignedRefillGate base rights s)
    (short : refillDirectCount s = 0#64) :
    TailSite base s (refillBlockGate s (refillCount s)) message (refillCount s) (refillResidual s) := by
  have pc := g.pc.trans (congrArg (base + ·) (if_pos short))
  have src : (refillBlockGate s (refillCount s)).regs.get .rbp =
      s.regs.get .rsi + BitVec.ofNat 64 (message.offset + refillCount s) := by
    rw [g.source, caller.offsetWord, BitVec.add_assoc, ← BitVec.ofNat_add]
  have fits := refillLength_partition s
  rw [refillDirect_short short, Nat.add_zero, caller.payload_count] at fits
  exact caller.refill_tail_site pc g.live g.text g.stack g.context src (congrArg (fun v : Val => v.toNat % 128) g.length) (Nat.le_of_eq fits)
    (fun p d f h => by rw [g.memory]; exact g.advance.preserves p (fun seen => d (caller.refill_destination_inside seen)) f h)

theorem CallerMemory.aligned_direct_preserved {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (g : AlignedRefillGate base rights s)
    (admitted : DirectAdmission base rights s (refillBlockGate s (refillCount s)))
    (p : Val) (noDest : ¬ (refillDestinationRegion s).Contains p)
    (noFrame : ¬ (regionSlice (frameRegion s) 8 712).Contains p)
    (noHash : ¬ (regionSlice (contextRegion s) 0 64).Contains p) :
    (refillDirectEnd s).mem.read p = (described s).mem.read p := by
  have same := caller.direct_return_preserved admitted g.stack g.context p noFrame noHash
  rw [g.count, g.memory] at same
  exact same.trans (g.advance.preserves p noDest noFrame noHash)

set_option maxRecDepth 8192 in
theorem CallerMemory.aligned_direct_site {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (g : AlignedRefillGate base rights s)
    (admitted : DirectAdmission base rights s (refillBlockGate s (refillCount s))) :
    TailSite base s (refillDirectEnd s) message (refillCount s + refillDirectBytes s) (refillResidual s) := by
  let out := refillDirectEnd s
  have returned := direct_return_view admitted
  rw [g.count] at returned
  change DirectReturnView base (refillBlockGate s (refillCount s)) out at returned
  have fits := refillLength_partition s
  rw [caller.payload_count] at fits
  have src : out.regs.get .rbp =
      s.regs.get .rsi + BitVec.ofNat 64 (message.offset + (refillCount s + refillDirectBytes s)) := by
    rw [returned.source, g.count, g.source, caller.offsetWord, show refillRemaining s >>> 7 <<< 7 = _ from refillDirectBytes_val s,
      BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  have text : loaded update base out := by
    intro i fit
    have width : Crypto.Keccak256.byteLength update = 305 := by decide +kernel
    let p := base + BitVec.ofNat 64 i
    have inside := caller_region_contains_offset _ caller.codeValid i (by change i < 2384; omega)
    have noCtx : ¬ (contextRegion s).Contains p := fun h => caller.contextCode p ⟨h, inside⟩
    have noFrame : ¬ (frameRegion s).Contains p := fun h => caller.frameCode p ⟨h, inside⟩
    have same := admitted.outside p noCtx noFrame
    rw [g.count] at same
    exact (congrArg UInt8.ofBitVec (same.trans (caller.refill_gate_preserved g p noCtx noFrame))).trans (caller.updateCode i fit)
  exact caller.refill_tail_site returned.pc returned.live text (returned.stack.trans g.stack)
    (returned.context.trans g.context) src (congrArg (fun v : Val => v.toNat % 128) (returned.remaining.trans g.length)) (Nat.le_of_eq fits)
    (fun p d => caller.aligned_direct_preserved g admitted p (fun seen => d (caller.refill_destination_inside seen)))


structure RefillEnd (base : Val) (rights : Authority) (s stage : Cpu) (message : Crypto.Reference.ByteList)
    (start : Nat) : Prop where
  site : TailSite base s stage message start (refillResidual s)
  preserves : ∀ p, ¬ (bufferRegion s).Contains p →
    ¬ (regionSlice (frameRegion s) 8 712).Contains p → ¬ (regionSlice (contextRegion s) 0 64).Contains p →
    stage.mem.read p = (described s).mem.read p
  path : UpdatePath (base - 176#64) rights s (tailReturned stage (refillResidual s))
  abi : ReturnResult s (tailCopied stage (refillResidual s)) (tailReturned stage (refillResidual s))
  copied : ∀ i : Fin (refillResidual s),
    (tailReturned stage (refillResidual s)).mem.read (s.regs.get .rdi + 72#64 + BitVec.ofNat 64 i.val) =
      stage.mem.read (s.regs.get .rsi + BitVec.ofNat 64 (message.offset + start) + BitVec.ofNat 64 i.val)
  frame : ∀ p, refillResidual s ≤ (p - (s.regs.get .rdi + 72#64)).toNat →
    (tailReturned stage (refillResidual s)).mem.read p = stage.mem.read p

theorem CallerMemory.aligned_short_end {base rights s message extent}
    (caller : CallerMemory base rights s message extent)
    (g : AlignedRefillGate base rights s)
    (align : ((afterSkip s).regs.get .rbp + BitVec.ofNat 64 (refillCount s)) &&& 7#64 = 0#64)
    (short : refillDirectCount s = 0#64) :
    RefillEnd base rights s (refillBlockGate s (refillCount s)) message (refillCount s) := by
  let stage := refillBlockGate s (refillCount s)
  let root := base - 176#64
  have h : root + 176#64 = base := BitVec.sub_add_cancel base 176#64
  have opening : Opening (root + 176#64) rights s := by rw [h]; exact caller.opening
  have branch : RepairedUpdateAccess (root + 176#64) rights (described s) skipRefill := by rw [h]; exact caller.skip_refill.1
  have gate : RepairedUpdateAccess (root + 176#64) rights (refillBlockStart s (refillCount s)) skipBlocks :=
    by rw [h]; exact g.gate
  have shortWord : ((refillBlockStart s (refillCount s)).regs.get .r12 >>> 7) = 0#64 := by
    rw [g.advance.length]; exact short
  have site := caller.aligned_short_site g short
  obtain ⟨place, input, restore⟩ := tail_admission caller site
  have tail : Crypto.SHA512Blocks.X86_64.Caller.UpdateTailPlacement (root + 176#64) rights stage (refillResidual s) :=
    by rw [h]; exact place
  have ret : ReturnPlacement (root + 176#64) rights s (tailCopied stage (refillResidual s)) := by rw [h]; exact restore
  obtain ⟨_, path, abi, bytes, outside⟩ := full_refill_short_tail_returns opening branch g.advance.full gate align
    (by rw [h]; exact caller.canonicalCode 178 (by decide)) shortWord tail input ret
  exact ⟨site, fun p d f h => by rw [g.memory]; exact g.advance.preserves p (fun seen => d (caller.refill_destination_inside seen)) f h, path, abi,
    by simpa only [site.context, site.source] using bytes,
    by simpa only [site.context] using outside⟩

theorem CallerMemory.aligned_direct_end {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (g : AlignedRefillGate base rights s)
    (align : ((afterSkip s).regs.get .rbp + BitVec.ofNat 64 (refillCount s)) &&& 7#64 = 0#64)
    (nonzero : refillDirectCount s ≠ 0#64)
    (admitted : DirectAdmission base rights s (refillBlockGate s (refillCount s))) :
    RefillEnd base rights s (refillDirectEnd s) message (refillCount s + refillDirectBytes s) := by
  let stage := refillDirectEnd s
  let root := base - 176#64
  have h : root + 176#64 = base := BitVec.sub_add_cancel base 176#64
  have opening : Opening (root + 176#64) rights s := by rw [h]; exact caller.opening
  have branch : RepairedUpdateAccess (root + 176#64) rights (described s) skipRefill := by rw [h]; exact caller.skip_refill.1
  have gate : RepairedUpdateAccess (root + 176#64) rights (refillBlockStart s (refillCount s)) skipBlocks :=
    by rw [h]; exact g.gate
  have nonzeroWord : ((refillBlockStart s (refillCount s)).regs.get .r12 >>> 7) ≠ 0#64 := by
    rw [g.advance.length]; exact nonzero
  have word : ((refillBlockStart s (refillCount s)).regs.get .r12 >>> 7) = refillDirectCount s := by
    rw [g.advance.length]; rfl
  have site := caller.aligned_direct_site g admitted
  obtain ⟨place, input, restore⟩ := tail_admission caller site
  have tail : Crypto.SHA512Blocks.X86_64.Caller.UpdateTailPlacement (root + 176#64) rights stage (refillResidual s) :=
    by rw [h]; exact place
  have ret : ReturnPlacement (root + 176#64) rights s (tailCopied stage (refillResidual s)) := by rw [h]; exact restore
  have stageEq : returned ((refillBlockStart s (refillCount s)).regs.get .r12 >>> 7).toNat
      (directTarget (refillBlockGate s (refillCount s))) = stage := by rw [word]; rfl
  obtain ⟨path, abi, _, bytes, outside⟩ := full_refill_direct_returns opening branch g.advance.full gate align
    (by rw [h]; exact caller.canonicalCode 178 (by decide)) nonzeroWord admitted.place
    (by dsimp only; rw [stageEq]; exact tail) (by dsimp only; rw [stageEq]; exact input)
    (by dsimp only; rw [stageEq]; exact ret)
  have ctx : stage.regs.get .rbx = s.regs.get .rdi := site.context
  have src := site.source
  change stage.regs.get .rbp = _ at src
  rw [stageEq] at path abi bytes outside
  exact ⟨site, (fun p d => caller.aligned_direct_preserved g admitted p (fun seen => d (caller.refill_destination_inside seen))), path, abi,
    by simpa only [ctx, src] using bytes, by simpa only [ctx] using outside⟩

end Crypto.SHA512Update.X86_64
