import Proofs.SHA512Update.X86FocusedReplay
import Proofs.SHA512Update.X86RefillOutput

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Update (pending chain ethLibChain seeded_chain_agrees seeded_chain_from_segments
  segmentBytes updateByteList)
open Crypto.Reference.SHA512Blocks (compressBlocks readBlocks)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64 (snapshot argumentBlocks)
open Crypto.SHA512Blocks.X86_64.Caller (tailCopied tailReturned)
open Crypto.SHA512Update.ARM64 (readInput StateMatches)
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 8192 in
theorem CallerMemory.aligned_direct_chain {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (enough : 128 ≤ fillCount s + (updateLengthWord s).toNat)
    (g : AlignedRefillGate base rights s) (admitted : DirectAdmission base rights s (refillBlockGate s (refillCount s))) :
    let ctx := s.regs.get .rdi
    (readInput (byteView (refillDirectEnd s).mem) ctx).chain =
      chain (readInput (byteView s.mem) ctx) message.bytes.data := by
  let ctx := s.regs.get .rdi
  let input := readInput (byteView s.mem) ctx
  let stage := refillBlockGate s (refillCount s)
  let core := refillDirectCore s
  let q := refillDirectCount s
  let k := refillCount s
  let out := refillDirectEnd s
  have sf : 704 + 16 ≤ (frameRegion s).bytes := by change 720 ≤ 768; decide
  have kept (p : Val) (away : ¬ (frameRegion s).Contains p) : core.mem.read p = stage.mem.read p :=
    caller.direct_stage_preserved admitted g.stack p (fun h => away (regionSlice_inside _ _ _ caller.frameValid sf p h))
  have coreCtx : core.regs.get .rdi = ctx := admitted.entered.context.trans g.context
  have first := caller.first_refill_chain active enough
  have seed : inputHash core = compressBlocks input.chain (readBlocks (pending input message.bytes.data) 1) := by
    have h := inputHash_of_context coreCtx (mem := stage.mem) (fun j small =>
      kept _ (fun found => caller.contextFrame _ ⟨caller_region_contains_offset _ caller.contextValid j (by change j < 200; omega), found⟩))
    rw [h, g.memory]
    exact first
  have qNat : q.toNat = (message.bytes.size - k) / 128 := by
    rw [refillDirectCount_nat, refillRemaining_nat, caller.payload_count]
  have bound : k + 128 * q.toNat ≤ message.bytes.size := by
    have h := refillLength_partition s
    rw [caller.payload_count] at h
    change k + refillDirectBytes s + refillResidual s = message.bytes.size at h
    have e : 128 * q.toNat = refillDirectBytes s := rfl
    rw [e]
    omega
  have src : core.regs.get .rsi = s.regs.get .rsi + BitVec.ofNat 64 (message.offset + k) := by
    rw [show core.regs.get .rsi = _ from admitted.entered.source, g.source, caller.offsetWord, BitVec.add_assoc, ← BitVec.ofNat_add]
  have payload := caller.snapshot_payload src bound (fun p inside => by
    have ctxAway : ¬ (contextRegion s).Contains p := fun h => caller.contextDescriptor p ⟨h, inside⟩
    have frameAway : ¬ (frameRegion s).Contains p := fun h => caller.frameDescriptor p ⟨h, inside⟩
    exact (kept p frameAway).trans (caller.refill_gate_preserved g p ctxAway frameAway))
  have blocks : argumentBlocks (snapshot core q) =
      readBlocks (segmentBytes message.bytes.data k (128 * ((message.bytes.size - k) / 128))).toArray
        ((message.bytes.size - k) / 128) := by
    change readBlocks (snapshot core q).data.toArray q.toNat = _
    rw [payload]
    exact congrArg (fun n => readBlocks (segmentBytes message.bytes.data k (128 * n)).toArray n) qNat
  obtain ⟨size, firstCount⟩ := caller.reference_refill_counts active enough
  have chainEq := seeded_chain_from_segments input message.bytes.data
  rw [seeded_chain_agrees, size, firstCount, show message.bytes.data.size = message.bytes.size from rfl] at chainEq
  have coreResult := admitted.place.core.result
  rw [g.count] at coreResult
  have ran := compression_chain coreResult coreCtx
  change (readInput (byteView out.mem) ctx).chain = chain input message.bytes.data
  rw [chainEq]
  apply ran.trans
  change compressBlocks (inputHash core) (argumentBlocks (snapshot core q)) = _
  rw [seed, blocks]

set_option maxHeartbeats 1500000 in
theorem CallerMemory.aligned_short_chain {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (enough : 128 ≤ fillCount s + (updateLengthWord s).toNat) (g : AlignedRefillGate base rights s)
    (short : refillDirectCount s = 0#64) :
    let ctx := s.regs.get .rdi
    (readInput (byteView (refillBlockGate s (refillCount s)).mem) ctx).chain =
      chain (readInput (byteView s.mem) ctx) message.bytes.data := by
  let ctx := s.regs.get .rdi
  let input := readInput (byteView s.mem) ctx
  have ⟨size, first⟩ := caller.reference_refill_counts active enough
  have chainEq := seeded_chain_from_segments input message.bytes.data
  rw [seeded_chain_agrees, size, first, show message.bytes.data.size = message.bytes.size from rfl] at chainEq
  have none : (message.bytes.size - refillCount s) / 128 = 0 := by
    rw [← caller.payload_count, ← refillRemaining_nat, ← refillDirectCount_nat, short]
    rfl
  have folded : chain input message.bytes.data =
      compressBlocks input.chain (readBlocks (pending input message.bytes.data) 1) := by
    rw [chainEq]
    simp only [none, readBlocks, List.range_zero, List.map_nil, compressBlocks, List.foldl_nil]
  exact (congrArg (fun m => (readInput (byteView m) ctx).chain) g.memory).trans
    ((caller.first_refill_chain active enough).trans folded.symm)

theorem CallerMemory.aligned_refill_update {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (active : updateCountWord s &&& 127#64 ≠ 0#64)
    (enough : 128 ≤ fillCount s + (updateLengthWord s).toNat)
    (align : ((afterSkip s).regs.get .rbp + BitVec.ofNat 64 (refillCount s)) &&& 7#64 = 0#64)
    (fit : (readInput (byteView s.mem) (s.regs.get .rdi)).count.toNat + message.bytes.size < 2^64) :
    let ctx := s.regs.get .rdi
    let input := readInput (byteView s.mem) ctx
    let stage := if refillDirectCount s = 0#64 then refillBlockGate s (refillCount s) else refillDirectEnd s
    let out := tailReturned stage (refillResidual s)
    UpdatePath (base - 176#64) rights s out ∧ ReturnResult s (tailCopied stage (refillResidual s)) out ∧
      StateMatches (byteView out.mem) ctx (updateByteList input message fit).2 ∧
      (readInput (byteView out.mem) ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.read p = s.mem.read p) := by
  have g := caller.aligned_refill_gate active enough align
  dsimp only
  by_cases short : refillDirectCount s = 0#64
  · rw [if_pos short]
    have endState := caller.aligned_short_end g align short
    have closed : RefillEnd base rights s (refillBlockGate s (refillCount s)) message (refillCount s + refillDirectBytes s) := by
      rw [refillDirect_short short, Nat.add_zero]
      exact endState
    exact caller.full_refill_output active enough fit closed (caller.aligned_short_chain active enough g short)
  · rw [if_neg short]
    have admitted := caller.aligned_refill_direct g align (caller.refill_entry active).source short
    exact caller.full_refill_output active enough fit (caller.aligned_direct_end g align short admitted)
      (caller.aligned_direct_chain active enough g admitted)

end Crypto.SHA512Update.X86_64
