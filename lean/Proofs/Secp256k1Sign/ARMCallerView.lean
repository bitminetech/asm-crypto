import Proofs.Secp256k1Sign.ARMPublish
import Proofs.Secp256k1Sign.ARMPair

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open ECDH.ARM64 (Reads)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue
open EthLib.Cryptography.Rfc6979 (NonceState nonceNext nonceReject nonceSeed)
attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32
attribute [local irreducible] draw Slots.merge operand nonceNext nonceReject
attribute [local irreducible] runDecoded decodedEvents advance loop reference tested framed
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.ARM64 (enter_caller)
open Crypto.Secp256k1.PointMul.ARM64 (aligned_saves)
open Crypto.Secp256k1.PointDouble.ARM64 (move)
open Arm64

def entryKey (s : State) := digestAt s.mem (s.readReg64 .x0)
def entryHash (s : State) := digestAt s.mem (s.readReg64 .x1)
def expected (s : State) := reference (entryKey s) (entryHash s)

structure CallerLayout (s : State) : Prop where
  hash : (⟨s.readReg64 .x1,32⟩ : Region).Valid
  separate : (frame s).Disjoint ⟨s.readReg64 .x1,32⟩
  saved : ∀ j, j < 96 → 64 ≤ (s.sp - 96#64 + BitVec.ofNat 64 j - s.readReg64 .x2).toNat
  destination : ∀ j, j < 64 → ¬ (frame s).Contains (s.readReg64 .x2 + BitVec.ofNat 64 j)
  stack : 1104 ≤ (s.sp).toNat

structure Pointers (s t : State) : Prop where
  key : t.readReg64 .x19 = s.readReg64 .x0
  hash : t.readReg64 .x20 = s.readReg64 .x1
  output : t.readReg64 .x21 = s.readReg64 .x2
  platform : t.readReg64 .x18 = s.readReg64 .x18

structure PublicCall (s t : State) : Prop where
  stack : s.sp = t.sp
  key : s.readReg64 .x0 = t.readReg64 .x0
  hash : s.readReg64 .x1 = t.readReg64 .x1
  output : s.readReg64 .x2 = t.readReg64 .x2
  link : s.readReg64 .lr = t.readReg64 .lr
  status : (expected s).status = (expected t).status

variable {fast os base a d e z} {s t u : State}

theorem PublicCall.validity (same : PublicCall s t) : valid (inputValue s) = valid (inputValue t) := by
  have left := validity_status (entryKey s) (entryHash s)
  have right := validity_status (entryKey t) (entryHash t)
  change valid (inputValue s) = decide ((expected s).status ≠ 4) at left
  rw [same.status] at left
  exact left.trans right.symm

theorem Initial.platform (c : Initial base s) : (pointed s).readReg64 .x18 = s.readReg64 .x18 := by
  have p : (framed s).readReg64 .x18 = s.readReg64 .x18 := by
    unfold framed
    rw [enter_caller _ _ c.aligned (aligned_saves c.aligned) (entry_spill_grant c)]
    rfl
  have keep (q : State) : (runDecoded pointers q).readReg64 .x18 = q.readReg64 .x18 := by
    simp (config := {decide := true}) [pointers,move,runDecoded,execInstWithSvc,execLogicalShift,
      evalLogical,shiftVal,shift64,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
      State.advancePC,RegFile.read,RegFile.write]
  exact (keep (framed s)).trans p

theorem Initial.pointers (c : Initial base s) : Pointers s (tested s) := by
  have f := decision c
  have p := pointed_effect c
  exact ⟨(f.saved 19 (by decide) (by decide)).trans p.key,
    (f.saved 20 (by decide) (by decide)).trans p.hash,
    (f.saved 21 (by decide) (by decide)).trans p.output,
    (f.saved 18 (by decide) (by decide)).trans c.platform⟩

theorem Initial.pool (c : Initial base s) : (tested s).readReg64 .x26 = primePool base + 104#64 := by
  rw [primePool,BitVec.add_assoc]
  exact ((decision c).saved 26 (by decide) (by decide)).trans (pointed_effect c).table

theorem Initial.outside (c : Initial base s) (p : BitVec 64) (away : ¬ (frame s).Contains p) :
    (tested s).mem.cells p = s.mem.cells p := by
  rw [(decision c).memory]
  exact framed_outside c p away

theorem Initial.key_before (c : Initial base s) :
    digestAt (tested s).mem ((tested s).readReg64 .x19) = entryKey s := by
  rw [c.pointers.key]
  apply digest_kept
  intro j
  exact c.outside _ (fun hit => c.frameInput _ ⟨hit,
    caller_region_contains_offset _ c.inputRead.valid j.val j.isLt⟩)

theorem Initial.hash_before (c : Initial base s) (layout : CallerLayout s) :
    digestAt (tested s).mem ((tested s).readReg64 .x20) = entryHash s := by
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
    (f : LoopResult fast os base a (tested s) t d e z) : ReturnReady s t := by
  have b := decision c
  have o := f.held.output.trans c.pointers.output
  refine ⟨f.held.stack.trans b.stack,o,f.held.platform.trans c.pointers.platform,⟨?_,?_⟩⟩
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

end Crypto.Secp256k1.Sign.ARM64
