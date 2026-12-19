import Proofs.Secp256k1Sign.RISCVPublish
import Proofs.Secp256k1Sign.RISCVPair

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runOps observations advance loop reference tested framed
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def entryKey (s : CPU) := digestAt s.mem (s.reg 10)
def entryHash (s : CPU) := digestAt s.mem (s.reg 11)
def expected (s : CPU) := reference (entryKey s) (entryHash s)

structure CallerLayout (s : CPU) : Prop where
  hash : (⟨s.reg 11,32⟩ : Region).Valid
  separate : (frame s).Disjoint ⟨s.reg 11,32⟩
  saved : ∀ j, j < 104 → 64 ≤ (s.reg 2 - 112#64 + BitVec.ofNat 64 j - s.reg 12).toNat
  destination : ∀ j, j < 64 → ¬ (frame s).Contains (s.reg 12 + BitVec.ofNat 64 j)
  stack : 1120 ≤ (s.reg 2).toNat

structure Pointers (s t : CPU) : Prop where
  key : t.reg 9 = s.reg 10
  hash : t.reg 18 = s.reg 11
  output : t.reg 19 = s.reg 12

structure PublicCall (s t : CPU) : Prop where
  stack : s.reg 2 = t.reg 2
  key : s.reg 10 = t.reg 10
  hash : s.reg 11 = t.reg 11
  output : s.reg 12 = t.reg 12
  status : (expected s).status = (expected t).status

variable {base d e z} {s t u : CPU}

theorem PublicCall.validity (same : PublicCall s t) : valid (inputValue s) = valid (inputValue t) := by
  have left := validity_status (entryKey s) (entryHash s)
  have right := validity_status (entryKey t) (entryHash t)
  change valid (inputValue s) = decide ((expected s).status ≠ 4) at left
  rw [same.status] at left
  exact left.trans right.symm

theorem Initial.pointers (c : Initial base s) : Pointers s (tested s) := by
  have f := decision c
  exact ⟨f.key,f.hash,f.output⟩

theorem Initial.pool (c : Initial base s) : (tested s).reg 25 = primePool base + 104#64 := by
  rw [primePool,BitVec.add_assoc]
  exact (decision c).table

theorem Initial.outside (c : Initial base s) (p : BitVec 64) (away : ¬ (frame s).Contains p) :
    (tested s).mem.cells p = s.mem.cells p := by
  rw [(decision c).memory]
  exact framed_outside c p away

theorem Initial.key_before (c : Initial base s) :
    digestAt (tested s).mem ((tested s).reg 9) = entryKey s := by
  rw [c.pointers.key]
  apply digest_kept
  intro j
  exact c.outside _ (fun hit => c.frameInput _ ⟨hit,
    caller_region_contains_offset _ c.keyRead.valid j.val j.isLt⟩)

theorem Initial.hash_before (c : Initial base s) (layout : CallerLayout s) :
    digestAt (tested s).mem ((tested s).reg 18) = entryHash s := by
  rw [c.pointers.hash]
  apply digest_kept
  intro j
  exact c.outside _ (fun hit => layout.separate _ ⟨hit,
    caller_region_contains_offset _ layout.hash j.val j.isLt⟩)

theorem Initial.setup (c : Initial base s) (b : Initial base t) (same : PublicCall s t) :
    SetupPair (tested s) (tested t) := by
  refine ⟨?_,?_,c.pointers.key.trans (same.key.trans b.pointers.key.symm),
    c.pointers.hash.trans (same.hash.trans b.pointers.hash.symm),c.pool.trans b.pool.symm⟩
  · rw [(decision c).pc,(decision b).pc,same.validity]
  · rw [(decision c).stack,(decision b).stack,same.stack]

theorem CallerLayout.return_ready (layout : CallerLayout s) (c : Initial base s)
    (f : LoopResult base (tested s) t d e z) : ReturnReady s t := by
  have b := decision c
  have o := f.held.output.trans c.pointers.output
  refine ⟨f.held.stack.trans b.stack,o,⟨?_,?_⟩⟩
  · intro j hj
    rw [← b.memory]
    apply f.stable
    have w := f.active.context.scalar.data.shape.space
    rw [f.held.stack] at w
    rw [w.work_eq,b.stack]
    have := layout.stack
    bv_omega
  · rw [o]
    exact layout.saved

end Crypto.Secp256k1.Sign.RISCV64
