import Proofs.Secp256k1Sign.X86Publish
import Proofs.Secp256k1Sign.X86Pair

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runOps parentTrace advance loop reference tested framed
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def entryKey (s : Cpu) := digestAt (byteView s.mem) (s.regs.get .rdi)
def entryHash (s : Cpu) := digestAt (byteView s.mem) (s.regs.get .rsi)
def expected (s : Cpu) := reference (entryKey s) (entryHash s)

structure CallerLayout (s : Cpu) : Prop where
  hash : (⟨s.regs.get .rsi,32⟩ : Region).Valid
  separate : (frame s).Disjoint ⟨s.regs.get .rsi,32⟩
  saved : ∀ j, j < 56 → 64 ≤ ((spills s).base + BitVec.ofNat 64 j - s.regs.get .rdx).toNat
  destination : ∀ j, j < 64 → ¬ (frame s).Contains (s.regs.get .rdx + BitVec.ofNat 64 j)
  stack : 1064 ≤ (s.regs.get .rsp).toNat
  top : (s.regs.get .rsp).toNat + 8 ≤ 2^64

structure Pointers (s t : Cpu) : Prop where
  key : t.regs.get .r12 = s.regs.get .rdi
  hash : t.regs.get .rsi = s.regs.get .rsi
  output : t.regs.get .r14 = s.regs.get .rdx

structure PublicCall (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  key : s.regs.get .rdi = t.regs.get .rdi
  hash : s.regs.get .rsi = t.regs.get .rsi
  output : s.regs.get .rdx = t.regs.get .rdx
  status : (expected s).status = (expected t).status

variable {fast os base a d e z} {s t u : Cpu}

theorem PublicCall.validity (same : PublicCall s t) : valid (inputValue s) = valid (inputValue t) := by
  have left := validity_status (entryKey s) (entryHash s)
  have right := validity_status (entryKey t) (entryHash t)
  change valid (inputValue s) = decide ((expected s).status ≠ 4) at left
  rw [same.status] at left
  exact left.trans right.symm

theorem Initial.pointers (c : Initial base a s) : Pointers s (tested s) := by
  have f := decision c
  exact ⟨f.key,f.hash,f.output⟩

theorem Initial.pool (c : Initial base a s) : (tested s).regs.get .r15 = primePool base + 104#64 := by
  rw [primePool,BitVec.add_assoc]
  exact (decision c).table

theorem Initial.outside (c : Initial base a s) (p : BitVec 64) (away : ¬ (frame s).Contains p) :
    (byteView (tested s).mem).cells p = (byteView s.mem).cells p := by
  rw [(decision c).memory]
  simp only [byteView,Arm64.Memory.ofFn,framed_outside c p away]

theorem Initial.key_before (c : Initial base a s) :
    digestAt (byteView (tested s).mem) ((tested s).regs.get .r12) = entryKey s := by
  rw [c.pointers.key]
  apply digest_kept
  intro j
  exact c.outside _ (fun hit => c.frameInput _ ⟨hit,
    caller_region_contains_offset _ c.inputRead.valid j.val j.isLt⟩)

theorem Initial.hash_before (c : Initial base a s) (layout : CallerLayout s) :
    digestAt (byteView (tested s).mem) ((tested s).regs.get .rsi) = entryHash s := by
  rw [c.pointers.hash]
  apply digest_kept
  intro j
  exact c.outside _ (fun hit => layout.separate _ ⟨hit,
    caller_region_contains_offset _ layout.hash j.val j.isLt⟩)

theorem Initial.setup {other} (c : Initial base a s) (b : Initial base other t) (same : PublicCall s t) :
    SetupPair (tested s) (tested t) := by
  refine ⟨?_,?_,c.pointers.key.trans (same.key.trans b.pointers.key.symm),
    c.pointers.hash.trans (same.hash.trans b.pointers.hash.symm),c.pool.trans b.pool.symm⟩
  · rw [(decision c).pc,(decision b).pc,same.validity]
  · rw [(decision c).stack,(decision b).stack,same.stack]

theorem CallerLayout.return_ready (layout : CallerLayout s) (c : Initial base a s)
    (f : LoopResult fast os base a (tested s) t d e z) : ReturnReady s t := by
  have b := decision c
  have o := f.held.output.trans c.pointers.output
  refine ⟨f.held.stack.trans b.stack,o,⟨?_,?_⟩⟩
  · intro j hj
    rw [← b.memory]
    apply f.stable
    have w := f.active.context.scalar.data.shape.space
    rw [f.held.stack] at w
    rw [w.work_eq,b.stack,spills_base]
    have := layout.stack
    have := layout.top
    bv_omega
  · rw [o]
    exact layout.saved

end Crypto.Secp256k1.Sign.X86_64
