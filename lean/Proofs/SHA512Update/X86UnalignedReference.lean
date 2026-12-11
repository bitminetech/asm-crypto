import Proofs.SHA512Update.X86UnalignedTail

namespace Crypto.SHA512Update.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.SHA512Block.X86_64 (hashAddress)
open Crypto.SHA512Blocks.X86_64 (snapshot argumentBlocks addresses returned CompressorResult)
open Crypto.Reference.SHA512Block (Block State compress)
open Crypto.Reference.SHA512Blocks (readState compressBlocks readBlocks)
open Crypto.ARM64.Imported (write64_cells_outside)
open Crypto.X86_64 (byteView byteView_read byteView_read64 byteView_write64)
open Crypto.ChaCha20 (readBytes)

attribute [local irreducible] BufferSite.enter slowPrepared

private theorem data_register (u : Cpu) : (addresses u).data = u.regs.get .rsi := rfl
private theorem byteView_cell {a b : Mem} {p : Val} (h : a.read p = b.read p) :
    (byteView a).cells p = (byteView b).cells p := by
  simp [byteView, Arm64.Memory.ofFn, h]

def contextChain (s : Cpu) : State := readState (readBytes (byteView s.mem) (s.regs.get .rbx) 64)

private theorem captureByte (m : Arm64.Memory) (p : Val) (n : Nat) (i : Fin n) :
    (readBytes m p n)[i.val].toBitVec = m.read8 (p + BitVec.ofNat 64 i.val) := by
  simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]

private theorem readBytes_eq {before after : Mem} {src dst : Val} {n : Nat}
    (each : ∀ i < n, after.read (dst + BitVec.ofNat 64 i) = before.read (src + BitVec.ofNat 64 i)) :
    readBytes (byteView after) dst n = readBytes (byteView before) src n := by
  apply Vector.ext
  intro i h
  apply UInt8.toBitVec_inj.mp
  simp only [readBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
  exact each i h

private theorem context_word (s : Cpu) (i : Fin 8) :
    (contextChain s).words.get i = s.mem.readSize .q (s.regs.get .rbx + BitVec.ofNat 64 (8 * i.val)) := by
  rw [byteView_read64]
  exact Crypto.SHA512Blocks.state_read64 (byteView s.mem) (s.regs.get .rbx)
    (readBytes (byteView s.mem) (s.regs.get .rbx) 64)
    (fun k => (captureByte (byteView s.mem) (s.regs.get .rbx) 64 k).symm) i

private theorem input_word (s : Cpu) (i : Fin 8) :
    (Crypto.SHA512Block.X86_64.inputHash s).words.get i =
      s.mem.readSize .q (hashAddress s + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;> rfl

private theorem state_ext {x y : State} (each : ∀ i : Fin 8, x.words.get i = y.words.get i) : x = y := by
  cases x
  cases y
  simp only [State.mk.injEq]
  exact ⟨each 0, each 1, each 2, each 3, each 4, each 5, each 6, each 7⟩

private theorem context_apart (p : Val) (i : Fin 64) :
    128 ≤ (p + BitVec.ofNat 64 i.val - (p + 72#64)).toNat := by
  rw [show p + BitVec.ofNat 64 i.val - (p + 72#64) = BitVec.ofNat 64 i.val - 72#64 by bv_omega]
  revert i
  decide +kernel

private theorem write64_byte_outside (m : Mem) (base p v : Val)
    (h : 8 ≤ (p - base).toNat) : (m.writeSize .q base v).read p = m.read p := by
  rw [← byteView_read, byteView_write64]
  exact Crypto.ARM64.Imported.read8_of_cell _ (write64_cells_outside _ _ _ _ h)

structure SlowMemory (s : Cpu) : Prop where
  scratchApart : ∀ i < 200, 16 ≤ (s.regs.get .rbx + BitVec.ofNat 64 i - (s.regs.get .rsp - 8#64)).toNat

private theorem scratch_slots (sp p : Val) (h : 16 ≤ (p - (sp - 8#64)).toNat) :
    8 ≤ (p - sp).toNat ∧ 8 ≤ (p - (sp - 8#64)).toNat := by
  have w : (16#64 : Val) ≤ p - (sp - 8#64) := h
  have h1 : (8#64 : Val) ≤ p - sp := by bv_omega
  have h2 : (8#64 : Val) ≤ p - (sp - 8#64) := by bv_omega
  exact ⟨h1, h2⟩

private theorem slow_entered_byte {root rights s} (g : SlowRound root rights s) (p : Val)
    (scratch : 16 ≤ (p - (s.regs.get .rsp - 8#64)).toNat) :
    (slowEntered s).mem.read p = (slowPrepared s).mem.read p := by
  have fx := slow_copy_effect g
  have mem : (slowEntered s).mem =
      ((slowPrepared s).mem.writeSize .q ((slowPrepared s).regs.get .rsp) 1#64).writeSize .q
        ((slowPrepared s).regs.get .rsp - 8#64) ((slowPrepared s).rip + 23#64) :=
    BufferSite.unaligned.entry_memory g.compress.live g.compress.call
  have safe := scratch_slots (s.regs.get .rsp) p scratch
  rw [mem, fx.stack, write64_byte_outside _ _ _ _ safe.2, write64_byte_outside _ _ _ _ safe.1]

set_option maxRecDepth 8192 in
private theorem slow_captured {root rights s} (g : SlowRound root rights s) (view : SlowMemory s) :
    Crypto.SHA512Block.X86_64.inputHash (slowEntered s) = contextChain s ∧
      argumentBlocks (snapshot (slowEntered s) 1#64) =
        readBlocks (readBytes (byteView s.mem) (s.regs.get .rbp) 128).toArray 1 := by
  have copy := slow_copy_effect g
  have entry := (BufferSite.unaligned.enter_replays g.compress.pc g.compress.live
    g.compress.args g.compress.count g.compress.call).2.2
  have hash : hashAddress (slowEntered s) = s.regs.get .rbx := entry.context.trans copy.context
  have data : (addresses (slowEntered s)).data = s.regs.get .rbx + 72#64 := by
    rw [data_register]
    exact entry.data.trans (congrArg (fun x : Val => x + 72#64) copy.context)
  constructor
  · apply state_ext
    intro i
    rw [input_word, context_word, hash, byteView_read64, byteView_read64]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    let offset := 8 * i.val + j.val
    have fit : offset < 64 := by dsimp [offset]; have := i.isLt; have := j.isLt; omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply byteView_cell
    change (slowEntered s).mem.read (s.regs.get .rbx + BitVec.ofNat 64 offset) =
      s.mem.read (s.regs.get .rbx + BitVec.ofNat 64 offset)
    exact (slow_entered_byte g _ (view.scratchApart offset (by omega))).trans
      (copy.outside _ (context_apart _ ⟨offset, fit⟩))
  · have capture : (snapshot (slowEntered s) 1#64).data = readBytes (byteView s.mem) (s.regs.get .rbp) 128 := by
      change readBytes (byteView (slowEntered s).mem) (addresses (slowEntered s)).data 128 = _
      rw [data]
      apply readBytes_eq
      intro j fit
      have safe : 16 ≤ (s.regs.get .rbx + 72#64 + BitVec.ofNat 64 j - (s.regs.get .rsp - 8#64)).toNat := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact view.scratchApart (72 + j) (by omega)
      exact (slow_entered_byte g _ safe).trans (copy.copied j fit)
    exact congrArg (fun bytes : Vector UInt8 128 => readBlocks bytes.toArray 1) capture

set_option maxRecDepth 8192 in
theorem slow_round_chain {root rights s} (g : SlowRound root rights s) (view : SlowMemory s) :
    contextChain (slowNext s) =
      compressBlocks (contextChain s) (readBlocks (readBytes (byteView s.mem) (s.regs.get .rbp) 128).toArray 1) := by
  have coord := slow_control_effect g
  have copy := slow_copy_effect g
  have entry := (BufferSite.unaligned.enter_replays g.compress.pc g.compress.live
    g.compress.args g.compress.count g.compress.call).2.2
  have hash : hashAddress (slowEntered s) = s.regs.get .rbx := entry.context.trans copy.context
  have core : CompressorResult (slowEntered s) (slowReturned s) (argumentBlocks (snapshot (slowEntered s) 1#64)) :=
    g.compress.core.result
  obtain ⟨state, read⟩ := slow_captured g view
  apply state_ext
  intro i
  rw [context_word, coord.context, coord.memory, ← hash, core.digest, state, read]
  rfl

attribute [local irreducible] returned

theorem slow_round_outside {root rights s} (g : SlowRound root rights s) (p : Val)
    (frame : 696 ≤ (p - (s.regs.get .rsp - 704#64)).toNat)
    (scratch : 16 ≤ (p - (s.regs.get .rsp - 8#64)).toNat)
    (chain : 64 ≤ (p - s.regs.get .rbx).toNat) (buffer : 128 ≤ (p - (s.regs.get .rbx + 72#64)).toNat) :
    (slowNext s).mem.read p = s.mem.read p := by
  have step := slow_control_effect g
  have copy := slow_copy_effect g
  have args := (BufferSite.unaligned.enter_replays g.compress.pc g.compress.live
    g.compress.args g.compress.count g.compress.call).2.2
  have stack : (slowEntered s).regs.get .rsp = s.regs.get .rsp - 8#64 :=
    args.stack.trans (congrArg (· - 8#64) copy.stack)
  have hash : hashAddress (slowEntered s) = s.regs.get .rbx := args.context.trans copy.context
  have core : CompressorResult (slowEntered s) (slowReturned s) (argumentBlocks (snapshot (slowEntered s) 1#64)) :=
    g.compress.core.result
  have apart : 696 ≤ (p - callerStack (slowEntered s) 648#64).toNat := by
    unfold callerStack
    rw [stack, BitVec.sub_sub, BitVec.sub_sub]
    exact frame
  have distinct : 64 ≤ (p - hashAddress (slowEntered s)).toNat := by rwa [hash]
  exact (congrArg (fun m : Mem => m.read p) step.memory).trans
    ((core.outside p apart distinct).trans ((slow_entered_byte g p scratch).trans (copy.outside p buffer)))

def slowBlocks (s : Cpu) (n : Nat) : List Block :=
  (List.range n).flatMap fun i =>
    readBlocks (readBytes (byteView s.mem) (s.regs.get .rbp + BitVec.ofNat 64 (128 * i)) 128).toArray 1

structure OutsideSlow (s : Cpu) (p : Val) : Prop where
  frame : 696 ≤ (p - (s.regs.get .rsp - 704#64)).toNat
  scratch : 16 ≤ (p - (s.regs.get .rsp - 8#64)).toNat
  chain : 64 ≤ (p - s.regs.get .rbx).toNat
  buffer : 128 ≤ (p - (s.regs.get .rbx + 72#64)).toNat

structure SlowRoundsEffect (s out : Cpu) (n : Nat) : Prop where
  chain : contextChain out = compressBlocks (contextChain s) (slowBlocks s n)
  stack : out.regs.get .rsp = s.regs.get .rsp
  context : out.regs.get .rbx = s.regs.get .rbx
  source : out.regs.get .rbp = s.regs.get .rbp + BitVec.ofNat 64 (128 * n)
  remaining : (out.regs.get .r12).toNat = (s.regs.get .r12).toNat - 128 * n
  outside : ∀ p, OutsideSlow s p → out.mem.read p = s.mem.read p

private theorem slow_blocks_succ (s : Cpu) (n : Nat) :
    slowBlocks s (n + 1) = slowBlocks s n ++ readBlocks
      (readBytes (byteView s.mem) (s.regs.get .rbp + BitVec.ofNat 64 (128 * n)) 128).toArray 1 := by
  simp [slowBlocks, List.range_succ]

theorem slow_rounds_effect {root rights s} (n : Nat)
    (admitted : ∀ i < n, SlowRound root rights (slowRounds s i))
    (scratch : SlowMemory s)
    (payload : ∀ i < n, ∀ j : Fin 128, OutsideSlow s (s.regs.get .rbp + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 j.val)) :
    SlowRoundsEffect s (slowRounds s n) n := by
  induction n with
  | zero =>
    exact ⟨rfl, rfl, rfl, (BitVec.add_zero _).symm, (Nat.sub_zero _).symm, fun _ _ => rfl⟩
  | succ n ih =>
    let mid := slowRounds s n
    let out := slowNext mid
    have past := ih (fun i h => admitted i (by omega)) (fun i h => payload i (by omega))
    have plan := admitted n (by omega)
    have step := slow_control_effect plan
    have ptr : mid.regs.get .rbp = s.regs.get .rbp + BitVec.ofNat 64 (128 * n) := past.source
    have common : readBytes (byteView mid.mem) (mid.regs.get .rbp) 128 =
        readBytes (byteView s.mem) (s.regs.get .rbp + BitVec.ofNat 64 (128 * n)) 128 := by
      rw [ptr]
      apply readBytes_eq
      intro j jlt
      exact past.outside _ (payload n (by omega) ⟨j, jlt⟩)
    have safe : SlowMemory mid := by
      constructor
      intro i hi
      rw [show mid.regs.get .rbx = _ from past.context, show mid.regs.get .rsp = _ from past.stack]
      exact scratch.scratchApart i hi
    have digest := slow_round_chain plan safe
    have chainEq : contextChain mid = _ := past.chain
    rw [common, chainEq] at digest
    have bytes : out.regs.get .rbp = s.regs.get .rbp + BitVec.ofNat 64 (128 * (n + 1)) := by
      rw [show out.regs.get .rbp = _ from step.source, ptr, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    have remaining : (out.regs.get .r12).toNat = (s.regs.get .r12).toNat - 128 * (n + 1) := by
      rw [show out.regs.get .r12 = _ from step.remaining, BitVec.toNat_sub_of_le (by exact plan.enough),
        show (mid.regs.get .r12).toNat = _ from past.remaining]
      change (s.regs.get .r12).toNat - 128 * n - 128 = _
      omega
    refine ⟨?_, step.stack.trans past.stack, step.context.trans past.context, bytes, remaining, ?_⟩
    · rw [slow_blocks_succ, compressBlocks, List.foldl_append]
      exact digest
    · intro p h
      have sp : mid.regs.get .rsp = _ := past.stack
      have ctx : mid.regs.get .rbx = _ := past.context
      have phys : OutsideSlow mid p := by
        constructor
        · rw [sp]; exact h.frame
        · rw [sp]; exact h.scratch
        · rw [ctx]; exact h.chain
        · rw [ctx]; exact h.buffer
      exact (slow_round_outside plan p phys.frame phys.scratch phys.chain phys.buffer).trans (past.outside p h)

end Crypto.SHA512Update.X86_64
