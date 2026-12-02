import Proofs.AES128CTR.X86CtrWrapperCalls

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Reference (AES128Key)
open Crypto.ChaCha20 (atByte)
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase store64_outside)
open Crypto.X86_64 (savedReg)
open Crypto.ARM64.Imported (region_store_delta)

def wrapperExpanded (s : Cpu) : Cpu := executeExpand (wrapperExpandEntry (wrapperGuard s))

def wrapperScheduleSlot (s : Cpu) (i : Fin 11) : Val := wrapperStack s + BitVec.ofNat 64 (64 * i.val)

structure WrapperExpandAccess (base : Val) (s : Cpu) : Prop where
  header : WrapperHeaderRead s
  failure : canonical (wrapperPC base 0x6f) = true
  expansion : canonical (expandPC base 0) = true
  resume : canonical (wrapperPC base 0x41) = true
  leaf : ExpandLeafAccess base (wrapperExpandEntry (wrapperGuard s))
  keyOutsideSaved : ∀ i : Fin 16, 48 ≤ (atByte (s.regs.get .rdi) i.val - savedBase s).toNat
  keyOutsideLink : ∀ i : Fin 16, 8 ≤ (atByte (s.regs.get .rdi) i.val - (wrapperStack s - 8#64)).toNat

structure WrapperExpandedResult (base : Val) (s out : Cpu) (key : AES128Key) : Prop where
  schedule : ∀ i : Fin 11, encryptReadPlanes out (wrapperScheduleSlot s i) = schedulePlanes key i
  counter : out.regs.get .rbp = s.regs.get .rsi
  input : out.regs.get .r12 = s.regs.get .rdx
  target : out.regs.get .r13 = s.regs.get .rcx
  count : out.regs.get .r14 = wrapperInputCount s
  stack : out.regs.get .rsp = wrapperStack s
  live : out.ms = none
  pc : out.rip = wrapperPC base 0x41
  frame : ∀ p, 704 ≤ (p - wrapperStack s).toNat → 664 ≤ (p - (wrapperStack s - 664#64)).toNat →
    out.mem.read p = (pushedMemory s 6).read p

attribute [local irreducible] wrapperExpandEntry wrapperGuard executeExpand

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem wrapper_expand_effect (base : Val) (s : Cpu) (key : AES128Key) (live : s.ms = none) (pc : s.rip = wrapperPC base 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat) (access : WrapperExpandAccess base s)
    (encoded : ∀ i : Fin 16, s.mem.read (atByte (s.regs.get .rdi) i.val) = key[i].toBitVec) :
    WrapperExpandedResult base s (wrapperExpanded s) key := by
  have entry := wrapper_guard_effect base s live pc access.header access.failure
  have leaf := access.leaf
  unfold wrapperExpanded
  generalize wrapperGuard s = guarded at entry leaf ⊢
  obtain ⟨guard, branch⟩ := entry
  have atCall : guarded.rip = wrapperPC base 0x36 := by rw [branch, if_neg (Nat.not_lt_of_le room)]
  have prep := wrapper_expand_call_effect base guarded guard.live atCall access.expansion
  generalize wrapperExpandEntry guarded = call at prep leaf ⊢
  have callRsp : call.regs.get .rsp = wrapperStack s - 8#64 := by rw [prep, Regs.get_set_same, guard.stack]
  have argument (r : GPR) (a : r ≠ .rdi) (b : r ≠ .rsi) (c : r ≠ .rsp) : call.regs.get r = guarded.regs.get r := by
    rw [prep, Regs.get_set_ne _ _ _ _ c.symm, Regs.get_set_ne _ _ _ _ b.symm, Regs.get_set_ne _ _ _ _ a.symm]
  have src : call.regs.get .rdi = s.regs.get .rdi := by
    rw [prep]
    simpa (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same] using guard.key
  have dst : call.regs.get .rsi = wrapperStack s := by
    rw [prep]
    simpa (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same] using guard.stack
  have mem : call.mem = (pushedMemory s 6).writeSize .q (wrapperStack s - 8#64) (wrapperPC base 0x41) := by
    rw [prep, guard.memory, guard.stack]
  have returned : call.mem.readSize .q (call.regs.get .rsp) = wrapperPC base 0x41 := by
    rw [callRsp, mem, readSize_writeSize_q]
  have keyBytes (i : Fin 16) : call.mem.read (call.regs.get .rdi + BitVec.ofNat 64 i.val) = key[i].toBitVec := by
    rw [src, mem]
    exact (store64_outside _ _ _ _ (access.keyOutsideLink i)).trans
      ((encrypt4_pushes_outside s _ (access.keyOutsideSaved i)).trans (encoded i))
  have liveCall : call.ms = none := (congrArg Cpu.ms prep).trans guard.live
  have native := expand_leaf_effect base call key liveCall (congrArg Cpu.rip prep) (by rw [returned]; exact access.resume) leaf keyBytes
  dsimp only at native
  generalize executeExpand call = expanded at native ⊢
  obtain ⟨keys, sp, cursor, active, saved, exterior⟩ := native
  have keep (r : GPR) (i : Fin 6) (target : savedReg i = r) (a : r ≠ .rdi) (b : r ≠ .rsi) (c : r ≠ .rsp) :
      expanded.regs.get r = guarded.regs.get r := by
    have item := saved i
    rw [target] at item
    exact item.trans (argument r a b c)
  refine ⟨?_, (keep .rbp 1 rfl (by decide) (by decide) (by decide)).trans guard.counter,
    (keep .r12 2 rfl (by decide) (by decide) (by decide)).trans guard.input,
    (keep .r13 3 rfl (by decide) (by decide) (by decide)).trans guard.target,
    (keep .r14 4 rfl (by decide) (by decide) (by decide)).trans guard.count,
    ?_, active, cursor.trans returned, ?_⟩
  · intro i
    have slot : expandOutputSlot call i = wrapperScheduleSlot s i := by unfold expandOutputSlot wrapperScheduleSlot; rw [dst]
    rw [← slot]
    exact keys i
  · rw [sp, callRsp, BitVec.sub_add_cancel]
  · intro p table stack
    have floor : expandStack call - 360#64 = wrapperStack s - 664#64 := by
      rw [expandStack, callerStack, callRsp]
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have link : wrapperStack s - 8#64 = (wrapperStack s - 664#64) + BitVec.ofNat 64 656 := by
      simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have away : 8 ≤ (p - (wrapperStack s - 8#64)).toNat := by
      rw [link]
      exact region_store_delta _ _ _ _ _ (by decide) stack
    have keep : expanded.mem.read p = call.mem.read p := exterior p (by rw [dst]; exact table)
      (by rw [floor]; exact Nat.le_trans (by decide) stack)
    rw [keep, mem]
    exact store64_outside _ _ _ _ away

end Crypto.AES128CTR.X86_64
