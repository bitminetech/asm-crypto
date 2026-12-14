import Proofs.AES128CTR.RISCV64SubWordPrepare

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.HMACSHA256.RISCV64 (aligned_link)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)

def subWordTransposeEntry (s : CPU) (inverse : Bool) : CPU :=
  (subWordBitsliceCall inverse).step (runDecoded (subWordArguments inverse) s)

def subWordSboxEntry (s : CPU) : CPU := subWordSboxCall.step (subWordArgument.step s)

def expansionKeeps (r : Reg) : Prop := r = 9#5 ∨ r = 18#5 ∨ r = 19#5 ∨ r = 20#5

def subWordResume (inverse : Bool) : Nat := if inverse then 0x8e else 0x7a
def subWordTransposeOffset (inverse : Bool) : Nat := if inverse then 0x80 else 0x6c

theorem expand_return_even (base : BitVec 64) (offset : Nat) (aligned : base.toNat % 2 = 0)
    (instruction : (expandOffset + offset) % 2 = 0) : (expandPC base offset).toNat % 2 = 0 := by
  rw [expandPC, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem subword_arguments_effect (s : CPU) (inverse : Bool) :
    runDecoded (subWordArguments inverse) s =
      ((s.advance 10).put 10#5 (subWordBuffer s)).put 11#5
        (s.pc + 2#64 + 0x1000#64 + (if inverse then 0x20e#64 else 0x21a#64)) := by
  let ready := (s.advance 2).put 10#5 (subWordBuffer s)
  let hi := (ready.advance 4).put 11#5 (ready.pc + 0x1000#64)
  change (hi.advance 4).put 11#5 (hi.reg 11#5 + _) = _
  rw [show hi.reg 11#5 = ready.pc + 0x1000#64 by
    dsimp [hi]; rw [Crypto.RISCV64.reg_put]; rfl]
  simp [hi, ready, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc]

private theorem transpose_call_state (base : BitVec 64) (s : CPU) (inverse : Bool)
    (pc : s.pc = expandPC base (subWordTransposeOffset inverse)) :
    subWordTransposeEntry s inverse = {(((s.put 10#5 (subWordBuffer s)).put 11#5
      (bitsliceDirectionAddress base inverse)).put 1#5 (expandPC base (subWordResume inverse))) with
      pc := base + BitVec.ofNat 64 bitsliceOffset} := by
  unfold subWordTransposeEntry subWordBitsliceCall
  rw [subword_arguments_effect, aes_call_effect]
  have ret : (s.advance 10).pc + 4#64 = expandPC base (subWordResume inverse) := by
    rw [Crypto.RISCV64.pc_advance, pc, expand_pc_plus, expand_pc_plus]
    cases inverse <;> rfl
  have dest : (s.advance 10).pc + (if inverse then 0x336#64 else 0x34a#64) =
      base + BitVec.ofNat 64 bitsliceOffset := by
    cases inverse <;>
      simp only [Crypto.RISCV64.pc_advance, pc, expandPC, subWordTransposeOffset, Bool.false_eq_true, if_false, if_true,
        BitVec.add_assoc] <;> rfl
  have direction : s.pc + 2#64 + 0x1000#64 + (if inverse then 0x20e#64 else 0x21a#64) =
      bitsliceDirectionAddress base inverse := by
    rw [pc]
    cases inverse <;> simp [expandPC, subWordTransposeOffset, bitsliceDirectionAddress, BitVec.add_assoc] <;> rfl
  simp only [Crypto.RISCV64.pc_put, ret, dest, direction]
  rfl

private theorem sbox_call_state (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0x7a) :
    subWordSboxEntry s = {((s.put 10#5 (subWordBuffer s)).put 1#5 (expandPC base 0x80)) with
      pc := base + BitVec.ofNat 64 sboxOffset} := by
  have args : subWordArgument.step s = (s.advance 2).put 10#5 (subWordBuffer s) := rfl
  unfold subWordSboxEntry subWordSboxCall
  rw [args, aes_call_effect]
  have ret : (s.advance 2).pc + 4#64 = expandPC base 0x80 := by
    rw [Crypto.RISCV64.pc_advance, pc, expand_pc_plus, expand_pc_plus]
  have dest : (s.advance 2).pc + 0x7c4#64 = base + BitVec.ofNat 64 sboxOffset := by
    rw [Crypto.RISCV64.pc_advance, pc, expandPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  simp only [Crypto.RISCV64.pc_put, ret, dest]
  rfl

structure SubWordCall (s entry : CPU) : Prop where
  sp : entry.reg 2#5 = s.reg 2#5
  data : entry.reg 10#5 = subWordBuffer s
  memory : entry.mem = s.mem
  keeps : ∀ r, expansionKeeps r → entry.reg r = s.reg r

private theorem reg_with_pc (s : CPU) (pc : BitVec 64) (r : Reg) : ({s with pc := pc}).reg r = s.reg r := rfl

theorem subword_transpose_entry (base : BitVec 64) (s : CPU) (inverse : Bool)
    (pc : s.pc = expandPC base (subWordTransposeOffset inverse)) :
    let entry := subWordTransposeEntry s inverse
    SubWordCall s entry ∧ entry.reg 11#5 = (bitsliceDirectionAddress base inverse) ∧
    entry.reg 1#5 = expandPC base (subWordResume inverse) ∧ entry.pc = base + BitVec.ofNat 64 bitsliceOffset := by
  have shape := transpose_call_state base s inverse pc
  let args := (((s.put 10#5 (subWordBuffer s)).put 11#5
    (bitsliceDirectionAddress base inverse)).put 1#5 (expandPC base (subWordResume inverse)))
  let entry := subWordTransposeEntry s inverse
  have reg (r : Reg) : entry.reg r = args.reg r := by
    rw [show entry = {args with pc := base + BitVec.ofNat 64 bitsliceOffset} from shape]
    exact reg_with_pc args _ r
  dsimp only
  change SubWordCall s entry ∧ _
  have memory : entry.mem = s.mem := by rw [show entry = _ from shape]; rfl
  have target : entry.pc = base + BitVec.ofNat 64 bitsliceOffset := by rw [show entry = _ from shape]
  refine ⟨⟨?_, ?_, memory, ?_⟩, ?_, ?_, target⟩
  · rw [reg]; simp (config := {decide := true}) [args, Crypto.RISCV64.reg_put]
  · rw [reg]; simp (config := {decide := true}) [args, Crypto.RISCV64.reg_put]
  · intro r keep
    rw [reg]
    rcases keep with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) [args, Crypto.RISCV64.reg_put]
  · change entry.reg 11#5 = _
    rw [reg]; simp (config := {decide := true}) [args, Crypto.RISCV64.reg_put]
  · change entry.reg 1#5 = _
    rw [reg]; simp (config := {decide := true}) [args, Crypto.RISCV64.reg_put]

theorem subword_sbox_entry (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0x7a) :
    let entry := subWordSboxEntry s
    SubWordCall s entry ∧ entry.reg 1#5 = expandPC base 0x80 ∧ entry.pc = base + BitVec.ofNat 64 sboxOffset := by
  have shape := sbox_call_state base s pc
  let args := (s.put 10#5 (subWordBuffer s)).put 1#5 (expandPC base 0x80)
  let entry := subWordSboxEntry s
  have reg (r : Reg) : entry.reg r = args.reg r := by
    rw [show entry = {args with pc := base + BitVec.ofNat 64 sboxOffset} from shape]
    exact reg_with_pc args _ r
  dsimp only
  change SubWordCall s entry ∧ _
  have memory : entry.mem = s.mem := by rw [show entry = _ from shape]; rfl
  have target : entry.pc = base + BitVec.ofNat 64 sboxOffset := by rw [show entry = _ from shape]
  refine ⟨⟨?_, ?_, memory, ?_⟩, ?_, target⟩
  · rw [reg]; simp (config := {decide := true}) [args, Crypto.RISCV64.reg_put]
  · rw [reg]; simp (config := {decide := true}) [args, Crypto.RISCV64.reg_put]
  · intro r keep
    rw [reg]
    rcases keep with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) [args, Crypto.RISCV64.reg_put]
  · change entry.reg 1#5 = _
    rw [reg]; simp (config := {decide := true}) [args, Crypto.RISCV64.reg_put]

def subWordTranspose (s : CPU) (inverse : Bool) : CPU := executeBitslice (subWordTransposeEntry s inverse)
def subWordSubstitute (s : CPU) : CPU := executeSbox (subWordSboxEntry s)

structure SubWordTransposeAccess (s : CPU) (inverse : Bool) : Prop where
  apart : BitsliceLeafSeparation (subWordTransposeEntry s inverse)
  direction : let entry := subWordTransposeEntry s inverse
    entry.mem.read64 (entry.reg 11#5) = if inverse then 1#64 else 0#64

structure SubWordResult (s out : CPU) (value : Words) (stackBytes : Nat) (next : BitVec 64) : Prop where
  planes : readPlanesAt out (subWordBuffer s) = value
  sp : out.reg 2#5 = s.reg 2#5
  cursor : out.pc = next
  keeps : ∀ r, expansionKeeps r → out.reg r = s.reg r
  bytes : ∀ p, 64 ≤ (p - subWordBuffer s).toNat →
    stackBytes ≤ (p - (s.reg 2#5 - BitVec.ofNat 64 stackBytes)).toNat → out.mem.cells p = s.mem.cells p

attribute [local irreducible] subWordTransposeEntry subWordSboxEntry executeBitslice executeSbox

set_option maxRecDepth 8192 in
theorem subword_transpose_effect (base : BitVec 64) (s : CPU) (inverse : Bool)
    (pc : s.pc = expandPC base (subWordTransposeOffset inverse)) (aligned : base.toNat % 2 = 0)
    (access : SubWordTransposeAccess s inverse) :
    SubWordResult s (subWordTranspose s inverse)
      ((if inverse then unbitslice else bitslice) (readPlanesAt s (subWordBuffer s))) 16 (expandPC base (subWordResume inverse)) := by
  let entry := subWordTransposeEntry s inverse
  let out := executeBitslice entry
  obtain ⟨call, mode, link, _⟩ := subword_transpose_entry base s inverse pc
  obtain ⟨memory, cursor, sp, _, key⟩ := bitslice_leaf_effect entry access.apart
  let value := (if inverse then unbitslice else bitslice) (readPlanesAt s (subWordBuffer s))
  have packed : out.mem = writeLanes (leafMemory entry) (subWordBuffer s) value (List.finRange 8) := by
    have input : (fun i : Fin 8 => entry.mem.read64 (laneAddress entry i)) = readPlanesAt s (subWordBuffer s) := by
      unfold laneAddress readPlanesAt mixLaneAddress
      rw [call.memory, call.data]
    change (executeBitslice entry).mem = _
    have direction : entry.mem.read64 (entry.reg 11#5) = if inverse then 1#64 else 0#64 := access.direction
    rw [memory, call.data, direction, input]
    cases inverse <;> rfl
  have even : (expandPC base (subWordResume inverse)).toNat % 2 = 0 :=
    expand_return_even base _ aligned (by cases inverse <;> decide)
  change SubWordResult s out value 16 (expandPC base (subWordResume inverse))
  refine ⟨?_, sp.trans call.sp, ?_, ?_, ?_⟩
  · funext i
    unfold readPlanesAt
    rw [packed, write_lanes_agree]
    have lane := writeWords_word (leafMemory entry) (subWordBuffer s) (fun j => value (Fin.ofNat 8 j)) 8 i.val i.isLt (by decide)
    dsimp only at lane
    rw [show Fin.ofNat 8 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at lane
    exact lane
  · change (executeBitslice entry).pc = _
    rw [cursor, link]
    exact aligned_link _ even
  · intro r keep
    refine Eq.trans ?_ (call.keeps r keep)
    rcases keep with rfl | later
    · exact key
    · exact bitslice_keeps_saved_reg entry r later
  · intro p buffer stack
    rw [packed, write_lanes_agree, writeWords_outside _ _ _ _ _ buffer]
    have away : 16 ≤ (p - leafStack entry).toNat := by rw [leafStack, call.sp]; exact stack
    exact (writeWords_outside _ _ _ _ _ away).trans (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) call.memory)

set_option maxRecDepth 8192 in
theorem subword_sbox_effect (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0x7a)
    (aligned : base.toNat % 2 = 0) (access : SboxLeafSeparation (subWordSboxEntry s)) :
    SubWordResult s (subWordSubstitute s) (substitute (readPlanesAt s (subWordBuffer s))) 320 (expandPC base 0x80) := by
  let entry := subWordSboxEntry s
  let out := executeSbox entry
  obtain ⟨call, link, _⟩ := subword_sbox_entry base s pc
  obtain ⟨value, _, cursor, sp, saved, _⟩ := sbox_leaf_effect entry access
  change SubWordResult s out _ 320 _
  refine ⟨?_, sp.trans call.sp, ?_, ?_, ?_⟩
  · have original : sourcePlanes entry = readPlanesAt s (subWordBuffer s) := by
      unfold sourcePlanes laneAddress readPlanesAt mixLaneAddress
      rw [call.memory, call.data]
    have result : (fun i => out.mem.read64 (laneAddress entry i)) = readPlanesAt out (subWordBuffer s) := by
      unfold laneAddress readPlanesAt mixLaneAddress
      rw [call.data]
    exact result.symm.trans (value.trans (congrArg substitute original))
  · change out.pc = _
    rw [show out.pc = _ from cursor, link]
    exact aligned_link _ (expand_return_even base _ aligned (by decide))
  · intro r keep
    refine Eq.trans ?_ (call.keeps r keep)
    rcases keep with rfl | rfl | rfl | rfl
    · exact saved 1
    · exact saved 2
    · exact saved 3
    · exact saved 4
  · intro p buffer stack
    have away : 320 ≤ (p - sboxStack entry).toNat := by rw [sboxStack, call.sp]; exact stack
    have dataAway : 64 ≤ (p - entry.reg 10#5).toNat := by rw [call.data]; exact buffer
    exact (sbox_leaf_frame entry access p away dataAway).trans (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) call.memory)

end Crypto.AES128CTR.RISCV64
