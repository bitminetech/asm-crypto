import Proofs.AES128CTR.RISCV64WrapperEntry
import Proofs.AES128CTR.RISCV64ExpandLeaf

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Reference (AES128Key)
open Crypto.Poly1305.RISCV64 (savedBase reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.ChaCha20 (atByte)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op width)

def wrapperExpandArguments : List Op := [scalar (.add 10 0 9) 2, scalar (.add 11 0 2) 2]
def wrapperExpandCall : Op := aesCall 0x5a4#64
def wrapperExpandEntry (s : CPU) : CPU := wrapperExpandCall.step (runDecoded wrapperExpandArguments s)
def wrapperExpanded (s : CPU) : CPU := executeExpand (wrapperExpandEntry (wrapperGuard s))
def wrapperScheduleSlot (s : CPU) (i : Fin 11) : BitVec 64 := wrapperStack s + BitVec.ofNat 64 (64 * i.val)

theorem wrapper_expand_code_bound :
    ((ctrInstructions.drop 25).take 3).mapM decodeChunk = some (wrapperExpandArguments ++ [wrapperExpandCall]) := by
  decide +kernel

private theorem wrapper_expand_args (s : CPU) :
    runDecoded wrapperExpandArguments s = ((s.advance 4).put 10#5 (s.reg 9#5)).put 11#5 (s.reg 2#5) := by
  simp (config := {decide := true}) [wrapperExpandArguments, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put]
  simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc, show s.reg 0#5 = 0#64 from rfl]

theorem wrapper_expand_call_effect (base : BitVec 64) (s : CPU) (pc : s.pc = wrapperPC base 0x58) :
    wrapperExpandEntry s = {(((s.put 10#5 (s.reg 9#5)).put 11#5 (s.reg 2#5)).put 1#5 (wrapperPC base 0x60)) with
      pc := expandPC base 0} := by
  rw [wrapperExpandEntry, wrapperExpandCall, wrapper_expand_args, aes_call_effect]
  have next : s.pc + 4#64 = wrapperPC base 0x5c := by rw [pc]; exact wrapper_pc_plus base 0x58 4
  have back : s.pc + 4#64 + 4#64 = wrapperPC base 0x60 := by rw [next]; exact wrapper_pc_plus base 0x5c 4
  have target : s.pc + 4#64 + 0x5a4#64 = expandPC base 0 := by
    rw [next, wrapperPC, expandPC, BitVec.add_assoc]
    rfl
  simp only [Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, back, target]
  rfl

structure WrapperExpandAccess (s : CPU) : Prop where
  header : WrapperHeaderRead s
  leaf : ExpandLeafAccess (wrapperExpandEntry (wrapperGuard s))
  keyOutsideSaved : ∀ i : Fin 16, 104 ≤ (atByte (s.reg 10#5) i.val - savedBase s).toNat

structure WrapperExpandedResult (base : BitVec 64) (s out : CPU) (key : AES128Key) : Prop where
  schedule : ∀ i : Fin 11, readPlanesAt out (wrapperScheduleSlot s i) = schedulePlanes key i
  counter : out.reg 18#5 = s.reg 11#5
  input : out.reg 19#5 = s.reg 12#5
  target : out.reg 20#5 = s.reg 13#5
  count : out.reg 21#5 = wrapperInputCount s
  stack : out.reg 2#5 = wrapperStack s
  pc : out.pc = wrapperPC base 0x60
  frame : ∀ p, 704 ≤ (p - wrapperStack s).toNat → 672 ≤ (p - (wrapperStack s - 672#64)).toNat →
    out.mem.cells p = (wrapperSavedMemory s).cells p

private theorem reg_with_pc (s : CPU) (pc : BitVec 64) (r : Reg) : ({s with pc := pc}).reg r = s.reg r := rfl

theorem wrapper_pc_even (base : BitVec 64) (offset : Nat) (aligned : base.toNat % 2 = 0) (atInstruction : (ctrOffset + offset) % 2 = 0) :
    (wrapperPC base offset).toNat % 2 = 0 := by
  rw [wrapperPC, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

attribute [local irreducible] wrapperExpandEntry wrapperGuard executeExpand

set_option maxRecDepth 8192 in
theorem wrapper_expand_effect (base : BitVec 64) (s : CPU) (key : AES128Key)
    (pc : s.pc = wrapperPC base 0) (aligned : base.toNat % 2 = 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat) (access : WrapperExpandAccess s)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 10#5) i.val) = key[i].toBitVec) :
    WrapperExpandedResult base s (wrapperExpanded s) key := by
  have entry := wrapper_guard_effect base s pc access.header
  have leaf := access.leaf
  unfold wrapperExpanded
  generalize wrapperGuard s = guarded at entry leaf ⊢
  obtain ⟨guard, branch⟩ := entry
  have atCall : guarded.pc = wrapperPC base 0x58 := by rw [branch, if_neg (Nat.not_lt_of_le room)]
  have prep := wrapper_expand_call_effect base guarded atCall
  generalize wrapperExpandEntry guarded = call at prep leaf ⊢
  let args := (((guarded.put 10#5 (guarded.reg 9#5)).put 11#5 (guarded.reg 2#5)).put 1#5 (wrapperPC base 0x60))
  have reg (r : Reg) : call.reg r = args.reg r := by rw [prep]; exact reg_with_pc args _ r
  have src : call.reg 10#5 = s.reg 10#5 := by
    rw [reg]
    simpa (config := {decide := true}) [args, Crypto.RISCV64.reg_put] using guard.key
  have dst : call.reg 11#5 = wrapperStack s := by
    rw [reg]
    simpa (config := {decide := true}) [args, Crypto.RISCV64.reg_put] using guard.stack
  have stack : call.reg 2#5 = wrapperStack s := by
    rw [reg]
    simpa (config := {decide := true}) [args, Crypto.RISCV64.reg_put] using guard.stack
  have back : call.reg 1#5 = wrapperPC base 0x60 := by rw [reg]; simp (config := {decide := true}) [args, Crypto.RISCV64.reg_put]
  have even : (call.reg 1#5).toNat % 2 = 0 := by rw [back]; exact wrapper_pc_even base _ aligned (by decide)
  have memory : call.mem = wrapperSavedMemory s := by rw [prep]; exact guard.memory
  have keyBytes (i : Fin 16) : call.mem.read8 (call.reg 10#5 + BitVec.ofNat 64 i.val) = key[i].toBitVec := by
    rw [src, memory]
    exact (read8_of_cell _ (writeWords_outside _ _ _ _ _ (access.keyOutsideSaved i))).trans (encoded i)
  have native := expand_leaf_effect base call key (congrArg CPU.pc prep) aligned even leaf keyBytes
  dsimp only at native
  generalize executeExpand call = expanded at native ⊢
  obtain ⟨keys, returned, outSP, saved, outside⟩ := native
  have kept (r : Reg) (i : Fin 13) (slot : (frameSlot i.val).register = r)
      (a : r ≠ 1#5) (b : r ≠ 10#5) (c : r ≠ 11#5) : expanded.reg r = guarded.reg r := by
    have h := saved i
    rw [slot, reg] at h
    unfold args at h
    simp only [Crypto.RISCV64.reg_put, if_neg a, if_neg b, if_neg c] at h
    split at h
    · rename_i zero
      have cleared : guarded.reg r = 0#64 := by
        rw [zero]
        rfl
      exact h.trans cleared.symm
    · exact h
  refine ⟨?_, (kept 18#5 3 rfl (by decide) (by decide) (by decide)).trans guard.counter,
    (kept 19#5 4 rfl (by decide) (by decide) (by decide)).trans guard.input,
    (kept 20#5 5 rfl (by decide) (by decide) (by decide)).trans guard.target,
    (kept 21#5 6 rfl (by decide) (by decide) (by decide)).trans guard.count,
    outSP.trans stack, returned.trans back, ?_⟩
  · intro i
    have slot : expandOutputSlot call i = wrapperScheduleSlot s i := by unfold expandOutputSlot wrapperScheduleSlot; rw [dst]
    rw [← slot]
    exact keys i
  · intro p table work
    have floor : expandStack call - 320#64 = wrapperStack s - 672#64 := by
      rw [expandStack, reservedStack, stack]
      simp [BitVec.sub_sub]
    exact (outside p (by rwa [dst]) (by rwa [floor])).trans (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) memory)

end Crypto.AES128CTR.RISCV64
