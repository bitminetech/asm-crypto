import Proofs.KzgBatchInverse.X86Lookup

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)

open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.Poly1305.X86_64 (localAccesses saveWord save_word_effect)
open Crypto.BlsG1Mul.Standard.X86_64 (observes_eq)

theorem clear_grants (s : Cpu) (auth : Authority) (live : s.ms = none)
    (w : ∀ j < 4, WriteWord auth (s.regs.get .r15 + BitVec.ofNat 64 (8*j))) :
    DataGrants auth skipZero s := by
  rw [step_bytes.2.2]
  refine ⟨⟨[],rfl,by simp⟩,
    ⟨[⟨true,_,8⟩],?_,word_grant auth true _ (w 0 (by decide))⟩,
    ⟨[⟨true,_,8⟩],?_,word_grant auth true _ (w 1 (by decide))⟩,
    ⟨[⟨true,_,8⟩],?_,word_grant auth true _ (w 2 (by decide))⟩,
    ⟨[⟨true,_,8⟩],?_,word_grant auth true _ (w 3 (by decide))⟩,
    ⟨[],rfl,by simp⟩,trivial⟩
  all_goals
    rw [zero_status_step _ live]
    try rw [save_word_effect _ _ 0 _ _ (by exact live)]
    try rw [save_word_effect _ _ 8 _ _ (by exact live)]
    try rw [save_word_effect _ _ 16 _ _ (by exact live)]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,saveWord,Crypto.ChaCha20.X86_64.fromReg,
      Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes]

theorem clear_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (dst : s.regs.get .r15 = t.regs.get .r15) :
    parentTrace skipZero s = parentTrace skipZero t ∧ (parentTrace skipZero s).length ≤ 6 := by
  rw [step_bytes.2.2]
  simp only [parentTrace,observes_eq]
  rw [zero_status_step _ ls,zero_status_step _ lt,
    save_word_effect _ _ 0 _ _ (by exact ls),
    save_word_effect _ _ 8 _ _ (by exact ls),
    save_word_effect _ _ 16 _ _ (by exact ls),
    save_word_effect _ _ 24 _ _ (by exact ls),
    save_word_effect _ _ 0 _ _ (by exact lt),
    save_word_effect _ _ 8 _ _ (by exact lt),
    save_word_effect _ _ 16 _ _ (by exact lt),
    save_word_effect _ _ 24 _ _ (by exact lt)]
  simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,saveWord,Crypto.ChaCha20.X86_64.fromReg,
    Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,pc,dst,zeroStatus]

variable {c d : Context} {s t : Cpu} {i : Nat}

theorem Cursor.skip_public (h : Cursor c i 264 s) (g : Cursor d i 264 t)
    (same : Public c d) (hi : i < c.req.count)
    (a : Addressed c i s) (z : Addressed d i t) :
    parentTrace skipZero s = parentTrace skipZero t ∧ (parentTrace skipZero s).length ≤ 6 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  have dst : s.regs.get .r15 = t.regs.get .r15 := by rw [a.output,z.output,same.req]
  exact clear_public s t h.live g.live pc dst

theorem Cursor.skip (h : Cursor c i 264 s) (hi : i < c.req.count) (a : Addressed c i s) :
    c.Path s (parentTrace skipZero s) (execute skipZero s) ∧ Cursor c i 220 (execute skipZero s) ∧
      Stored (slot c.req.dest i) (view s) (view (execute skipZero s)) (encodeValue (0 : Fr)) := by
  have w := h.ready.writable (h.layout.output hi) (fun p hit => .inr (h.layout.valid.writes hi p hit))
  rw [← a.output] at w
  have eff := clear_output s h.live (by
    rw [h.pc,show c.base + BitVec.ofNat 64 264 - 44#64 = c.base + BitVec.ofNat 64 220 by bv_omega]
    exact h.ready.canonical_at _ (by decide))
  have path : c.Path s (parentTrace skipZero s) (execute skipZero s) :=
    .main (fragment_replay (fragments c.adx).skipZeroOK h.pc h.ready.code h.ready.rights
      (clear_grants s c.auth h.live w) eff.2.2.2)
  have mem : view (execute skipZero s) = writeWords (view s) (slot c.req.dest i).base (fun _ => 0) 4 := by
    rw [← a.output];exact eff.2.2.1
  have store : Stored (slot c.req.dest i) (view s) (view (execute skipZero s)) (encodeValue (0 : Fr)) := by
    rw [mem];exact stored_zero _ _ (h.layout.output hi).valid rfl
  refine ⟨path,⟨?_,h.active.output path (store.output h.layout.valid hi).2.2,?_⟩,store⟩
  · refine ⟨eff.2.2.2,?_,?_,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) [eff.1,h.stack,h.source,h.dest,h.count,h.index]
  · rw [eff.2.1,h.pc];bv_omega

end Crypto.Kzg.BatchInverse.X86_64
