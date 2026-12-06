import Proofs.AES128GCMAD.X86AuthTiming
import Proofs.AES128GCMAE.X86WritebackCode

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataPermitted loadWord load_word_effect)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeAddresses)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (DataGrants observations ctrAccesses)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapper_pc_plus wrapperStack workspace_address blockAt limbs_block_value
  combineTagWord combine_tag_word tagLow tagHigh)
open Crypto.Reference (gcmBlockValue gcmTag gcmEncryptedPayload gcmEncryptedPayload_size aes128Expand)
open AES128GHASH.X86_64 (limbsAt reverseWord)

private theorem combine_code : combineTag = [loadWord .rax .rsp 768#64 8, combineTagWord .rax 720#64,
    loadWord .rdx .rsp 776#64 8, combineTagWord .rdx 728#64] := by decide +kernel

structure TagWords (s out : Cpu) : Prop where
  first : out.regs.get .rax = tagLow s
  second : out.regs.get .rdx = tagHigh s
  stack : out.regs.get .rsp = s.regs.get .rsp
  mem : out.mem = s.mem
  pc : out.rip = s.rip + 32#64
  live : out.ms = none
  kept : ∀ r, r ≠ .rax → r ≠ .rdx → out.regs.get r = s.regs.get r

attribute [local irreducible] Mem.readSize Mem.writeSize

private theorem combine_effect (s : Cpu) (live : s.ms = none) : TagWords s (execute combineTag s) := by
  rw [combine_code]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [load_word_effect, combine_tag_word, live,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro r a b
  simp only [Regs.get_set_ne _ _ _ _ a.symm, Regs.get_set_ne _ _ _ _ b.symm]

private theorem stack_word (s : Cpu) (dst : GPR) (off : Val) :
    ctrAccesses s (loadWord dst .rsp off 8) = some [⟨false, s.regs.get .rsp + off, 8⟩] := by
  change some [(⟨false, (fromReg .rsp off).addr s (s.rip + 8#64), 8⟩ : DataAccess)] = _
  simp [fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

private theorem mask_word (s : Cpu) (dst : GPR) (off : Val) :
    ctrAccesses s (combineTagWord dst off) = some [⟨false, s.regs.get .rsp + off, 8⟩] := by
  change some [(⟨false, (fromReg .rsp off).addr s (s.rip + 8#64), 8⟩ : DataAccess)] = _
  simp [fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

def combinedAccesses (stack : Val) : List (List DataAccess) :=
  [[⟨false, stack + 768#64, 8⟩], [⟨false, stack + 720#64, 8⟩],
    [⟨false, stack + 776#64, 8⟩], [⟨false, stack + 728#64, 8⟩]]

theorem combined_trace (s : Cpu) (live : s.ms = none) :
    observations combineTag s = staticEvents s.rip combineTag (combinedAccesses (s.regs.get .rsp)) := by
  rw [combine_code]
  simp (config := {decide := true}) only [combinedAccesses, observations, stack_word, mask_word,
    load_word_effect, combine_tag_word, live, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc,
    BitVec.reduceAdd, Option.getD_some, staticEvents, rangeAddresses, List.zip_cons_cons, List.zip_nil_left]
  rfl

private theorem combined_grants {base : Val} (call : Invocation base) {s : Cpu}
    (live : s.ms = none) (stack : s.regs.get .rsp = wrapperStack call.cpu) : DataGrants call.authority combineTag s := by
  rw [combine_code]
  have read (off : Nat) (fits : off + 8 ≤ 824) :
      DataPermitted call.authority ⟨false, wrapperStack call.cpu + BitVec.ofNat 64 off, 8⟩ := by
    rw [workspace_address, BitVec.add_assoc, ← show BitVec.ofNat 64 664 = 664#64 from rfl, ← BitVec.ofNat_add]
    exact stack_read call (664 + off) 8 (by omega)
  refine ⟨⟨_, stack_word .., ?_⟩, ⟨_, mask_word .., ?_⟩, ⟨_, stack_word .., ?_⟩,
    ⟨_, mask_word .., ?_⟩, trivial⟩
  · rw [stack]; exact only_access (read 768 (by decide))
  · simp (config := {decide := true}) only [load_word_effect, live, Regs.get_set_ne, stack]
    exact only_access (read 720 (by decide))
  · simp (config := {decide := true}) only [load_word_effect, combine_tag_word, live, Regs.get_set_ne, stack]
    exact only_access (read 776 (by decide))
  · simp (config := {decide := true}) only [load_word_effect, combine_tag_word, live, Regs.get_set_ne, stack]
    exact only_access (read 728 (by decide))

private theorem reverse_xor (a b : Val) : Arm64.rev64 (a ^^^ b) = Arm64.rev64 a ^^^ Arm64.rev64 b := by
  simp only [Arm64.rev64, BitVec.extractLsb'_xor, ← BitVec.xor_append]

private theorem folded_words (s : Cpu) :
    Arm64.rev64 (tagLow s) ++ Arm64.rev64 (tagHigh s) =
      gcmBlockValue (blockAt s.mem (s.regs.get .rsp + 768#64)) ^^^
      gcmBlockValue (blockAt s.mem (s.regs.get .rsp + 720#64)) := by
  rw [← limbs_block_value, ← limbs_block_value]
  simp only [limbsAt, AES128GHASH.Limbs.pack, tagLow, tagHigh, reverseWord,
    reverse_xor, BitVec.add_assoc, BitVec.reduceAdd]
  exact BitVec.xor_append.symm

private theorem tag_value {base : Val} (call : Invocation base) {s : Cpu}
    (hash : HashState call s (authenticationValue call)) :
    Arm64.rev64 (tagLow s) ++ Arm64.rev64 (tagHigh s) =
      gcmBlockValue (gcmTag (aes128Expand call.key) call.iv call.associated.bytes (gcmEncryptedPayload call.sealed.bytes)) := by
  rw [folded_words, hash.stack, show gcmBlockValue (blockAt s.mem (wrapperStack call.cpu + 768#64)) = _
    from hash.accum, hash.material.mask]
  have roundTrip (x : BitVec 128) : BitVec.ofNat 128 (x.toNat % 256 ^ 16) = x := by
    rw [show 256 ^ 16 = 2 ^ 128 from rfl, Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [gcmTag, gcmBlockValue, EthLib.Base.ByteOrder.ofBE_toBE, roundTrip,
    authenticationValue, textValue, aadValue, hashKey, lengthBlock, gcmEncryptedPayload_size]

structure TagReady {base : Val} (call : Invocation base) (source out : Cpu) : Prop where
  pc : out.rip = wrapperPC base 0x1cf
  state : HashState call out (authenticationValue call)
  mem : out.mem = source.mem
  expected : Arm64.rev64 (out.regs.get .rax) ++ Arm64.rev64 (out.regs.get .rdx) =
    gcmBlockValue (gcmTag (aes128Expand call.key) call.iv call.associated.bytes (gcmEncryptedPayload call.sealed.bytes))

set_option maxRecDepth 11500 in
theorem combine_tag {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s)
    (pc : s.rip = wrapperPC base 0x1af) (hash : HashState call s (authenticationValue call)) :
    let out := execute combineTag s
    LinkedReplay (family base) call.authority s
      (staticEvents (wrapperPC base 0x1af) combineTag (combinedAccesses (wrapperStack call.cpu))) out ∧ TagReady call s out := by
  let out := execute combineTag s
  have effect := combine_effect s hash.live
  have replay := wrapper_fragment checked_fragments.2.2.2.2.2.2.2.2.2.1 pc
    ((call.images.kept call.imagesAllowed start) .wrapper) (call.imagesAllowed .wrapper)
    (combined_grants call hash.live hash.stack) effect.live
  rw [combined_trace s hash.live, pc, hash.stack] at replay
  have work : WorkRegisters call out := by
    constructor
    · apply hash.work.arguments.kept
      intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> exact effect.kept _ (by decide) (by decide)
    · rw [effect.kept _ (by decide) (by decide)]
      exact hash.work.count
  have next : out.rip = wrapperPC base 0x1cf := by rw [show out.rip = _ from effect.pc, pc, wrapper_pc_plus]
  refine ⟨replay, ⟨next, ⟨effect.stack.trans hash.stack, effect.live, work, ?_, ?_, ?_⟩, effect.mem, ?_⟩⟩
  · simpa only [accumulator, effect.mem] using hash.accum
  · exact hash.material.preserved (fun p _ => congrArg (fun m : Mem => m.read p) effect.mem)
  · intro p away
    rw [effect.mem]
    exact hash.frame p away
  · rw [effect.first, effect.second]
    exact tag_value call hash

end Crypto.AES128GCMAD.X86_64
