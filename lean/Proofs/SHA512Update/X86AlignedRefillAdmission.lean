import Proofs.SHA512Update.X86RefillFrame
import Proofs.SHA512Update.X86FullRefillDirect

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess skipBlocks)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText observedDataGrants)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64.FieldReplay (loaded)

def refillRemaining (s : Cpu) := updateLengthWord s - BitVec.ofNat 64 (refillCount s)
def bufferRegion (s : Cpu) := regionSlice (contextRegion s) 72 128

theorem buffer_region_valid {base rights s message extent}
    (caller : CallerMemory base rights s message extent) : (bufferRegion s).Valid :=
  regionSlice_valid _ _ _ caller.contextValid (by change 200 ≤ 200; decide)

theorem CallerMemory.buffer_region_inside {base rights s message extent}
    (caller : CallerMemory base rights s message extent) {p : Val} (seen : (bufferRegion s).Contains p) :
    (contextRegion s).Contains p :=
  regionSlice_inside _ _ _ caller.contextValid (by change 200 ≤ 200; decide) p seen

def refillDestinationRegion (s : Cpu) := regionSlice (contextRegion s) (72 + fillCount s) (refillCount s)

theorem refillRemaining_nat (s : Cpu) : (refillRemaining s).toNat = (updateLengthWord s).toNat - refillCount s := by
  have len : refillCount s ≤ (updateLengthWord s).toNat := Nat.min_le_left _ _
  have bound := (updateLengthWord s).isLt
  have word : (BitVec.ofNat 64 (refillCount s)).toNat = refillCount s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold refillRemaining
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, word]; exact len), word]

theorem CallerMemory.refill_copy_preserved {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (p : Val) (outside : ¬ (refillDestinationRegion s).Contains p) :
    (refillGateDone (afterSkip s) (refillCount s)).mem.read p = (described s).mem.read p := by
  have g := caller.refill_admission active
  obtain ⟨effect, _⟩ := refill_routed_effect g.copy
  obtain ⟨fit, valid, edge⟩ := caller.refill_context_geometry
  have dest : (afterSkip s).regs.get .rbx + 72#64 + (afterSkip s).regs.get .r13 = refillDestination s := by
    rw [g.entry.context, g.entry.fill, refillDestination]
  have keep := effect.outside p (by rw [dest, ← edge]; exact caller_outside_delta _ valid p outside)
  rwa [g.entry.memory] at keep

structure RefillAdvance (base : Val) (rights : Authority) (s : Cpu) : Prop where
  full : FullRefill (base - 176#64) rights (afterSkip s) (refillCount s)
  pc : (refillBlockStart s (refillCount s)).rip =
    base + (if ((afterSkip s).regs.get .rbp + BitVec.ofNat 64 (refillCount s)) &&& 7#64 = 0#64 then 141#64 else 231#64)
  live : (refillBlockStart s (refillCount s)).ms = none
  text : loaded update base (refillBlockStart s (refillCount s))
  stack : (refillBlockStart s (refillCount s)).regs.get .rsp = s.regs.get .rsp - 56#64
  context : (refillBlockStart s (refillCount s)).regs.get .rbx = s.regs.get .rdi
  source : (refillBlockStart s (refillCount s)).regs.get .rbp =
    s.regs.get .rsi + updateOffsetWord s + BitVec.ofNat 64 (refillCount s)
  length : (refillBlockStart s (refillCount s)).regs.get .r12 = refillRemaining s
  preserves : ∀ p, ¬ (refillDestinationRegion s).Contains p →
    ¬ (regionSlice (frameRegion s) 8 712).Contains p → ¬ (regionSlice (contextRegion s) 0 64).Contains p →
    (refillBlockStart s (refillCount s)).mem.read p = (described s).mem.read p

set_option maxRecDepth 8192 in
theorem CallerMemory.refill_advance {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (enough : 128 ≤ fillCount s + (updateLengthWord s).toNat) :
    RefillAdvance base rights s := by
  let t := afterSkip s
  let n := refillCount s
  let dst := refillDestinationRegion s
  let stage := refillGateDone t n
  let resume := refillResume t n
  let out := refillBlockStart s n
  have g := caller.refill_entry active
  have full := caller.full_refill_plan active enough
  obtain ⟨view, pc⟩ := full_refill_route_effect full
  obtain ⟨copy, _⟩ := refill_routed_effect full.refill
  obtain ⟨prior, position⟩ := full_refill_resume_effect full
  have position : resume.rip = base + 132#64 := by simpa only [BitVec.sub_add_cancel] using position
  have can : canonical (resume.rip + 99#64) = true := by
    rw [position, BitVec.add_assoc]
    exact caller.canonicalCode 231 (by decide)
  have mem : out.mem = resume.mem := (alignment_gate_effect resume prior.live can).2.2.1
  have keep (p : Val) (noDest : ¬ dst.Contains p)
      (noFrame : ¬ (regionSlice (frameRegion s) 8 712).Contains p)
      (noHash : ¬ (regionSlice (contextRegion s) 0 64).Contains p) :
      out.mem.read p = (described s).mem.read p := by
    rw [mem]
    exact (caller.buffer_return_preserved full.compressor (copy.stack.trans g.stack)
      (copy.context.trans g.context) p noFrame noHash).trans (caller.refill_copy_preserved active p noDest)
  have text : loaded update base out := by
    intro i fit
    have width : Crypto.Keccak256.byteLength update = 305 := by decide +kernel
    let p := base + BitVec.ofNat 64 i
    have inside := caller_region_contains_offset _ caller.codeValid i (by change i < 2384; omega)
    have noContext : ¬ (contextRegion s).Contains p := fun h => caller.contextCode p ⟨h, inside⟩
    have noFrame : ¬ (frameRegion s).Contains p := fun h => caller.frameCode p ⟨h, inside⟩
    obtain ⟨df, _, _⟩ := caller.refill_context_geometry
    have same := keep p (fun h => noContext (regionSlice_inside _ _ _ caller.contextValid df p h))
      (fun h => noFrame (regionSlice_inside _ _ _ caller.frameValid (by change 720 ≤ 768; decide) p h))
      (fun h => noContext (regionSlice_inside _ _ _ caller.contextValid (by change 64 ≤ 200; decide) p h))
    exact (congrArg UInt8.ofBitVec (same.trans (described_bytes caller.opening p (caller.save_away p noFrame)
      (caller.count_away p noContext)))).trans (caller.updateCode i fit)
  exact ⟨full, by simpa only [BitVec.sub_add_cancel] using pc, view.live, text, view.stack.trans g.stack,
    view.context.trans g.context, view.source.trans (congrArg (· + BitVec.ofNat 64 n) g.source),
    view.remaining.trans (congrArg (· - BitVec.ofNat 64 n) g.length), keep⟩

structure AlignedRefillGate (base : Val) (rights : Authority) (s : Cpu) : Prop where
  advance : RefillAdvance base rights s
  gate : RepairedUpdateAccess base rights (refillBlockStart s (refillCount s)) skipBlocks
  pc : (refillBlockGate s (refillCount s)).rip =
    base + (if refillRemaining s >>> 7 = 0#64 then 178#64 else 150#64)
  live : (refillBlockGate s (refillCount s)).ms = none
  text : loaded update base (refillBlockGate s (refillCount s))
  stack : (refillBlockGate s (refillCount s)).regs.get .rsp = s.regs.get .rsp - 56#64
  context : (refillBlockGate s (refillCount s)).regs.get .rbx = s.regs.get .rdi
  source : (refillBlockGate s (refillCount s)).regs.get .rbp =
    s.regs.get .rsi + updateOffsetWord s + BitVec.ofNat 64 (refillCount s)
  length : (refillBlockGate s (refillCount s)).regs.get .r12 = refillRemaining s
  count : (refillBlockGate s (refillCount s)).regs.get .rdx = refillRemaining s >>> 7
  memory : (refillBlockGate s (refillCount s)).mem = (refillBlockStart s (refillCount s)).mem

set_option maxRecDepth 8192 in
theorem CallerMemory.aligned_refill_gate {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (enough : 128 ≤ fillCount s + (updateLengthWord s).toNat)
    (aligned : ((afterSkip s).regs.get .rbp + BitVec.ofNat 64 (refillCount s)) &&& 7#64 = 0#64) :
    AlignedRefillGate base rights s := by
  let n := refillCount s
  let x := refillBlockStart s n
  let y := refillBlockGate s n
  have g := caller.refill_advance active enough
  have pc : x.rip = base + 141#64 := g.pc.trans (congrArg (base + ·) (if_pos aligned))
  have h := block_gate_effect x g.live (by rw [pc, BitVec.add_assoc]; exact caller.canonicalCode 178 (by decide))
  have grants : observedDataGrants rights skipBlocks x := by
    repeat' apply And.intro
    all_goals first | exact ⟨[], rfl, by simp⟩ | trivial
  have gate : RepairedUpdateAccess base rights x skipBlocks :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update 141 skipBlocks = true by decide +kernel)
      pc g.text caller.image_authority grants h.2.1
  have kept (r : GPR) (ne : r ≠ .rdx) : y.regs.get r = x.regs.get r := by
    change (run skipBlocks x).regs.get r = _
    rw [h.2.2.1]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm ne)
  have done : y.rip = base + (if refillRemaining s >>> 7 = 0#64 then 178#64 else 150#64) := by
    change (run skipBlocks x).rip = _
    rw [h.1, pc, g.length, BitVec.add_assoc]
    split <;> rfl
  have count : y.regs.get .rdx = refillRemaining s >>> 7 := by
    change (run skipBlocks x).regs.get .rdx = _
    rw [h.2.2.1, Regs.get_set_same, g.length]
  exact ⟨g, gate, done, h.2.1, Crypto.Ed25519.PublicKey.X86_64.fragment_keepsOtherText gate caller.image_authority g.text,
    (kept .rsp (by decide)).trans g.stack, (kept .rbx (by decide)).trans g.context,
    (kept .rbp (by decide)).trans g.source, (kept .r12 (by decide)).trans g.length, count, h.2.2.2⟩

end Crypto.SHA512Update.X86_64
