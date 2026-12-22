import Proofs.Secp256k1Sign.ARMLoader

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
attribute [local irreducible] runDecoded decodedEvents advance loop reference tested framed expected
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

def messageBuffer (s : State) : Region := ⟨(s.readReg64 .x1),32⟩
def resultBuffer (s : State) : Region := ⟨(s.readReg64 .x2),64⟩

structure Invocation (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s : State) : Prop where
  front : Front fast os base a s
  loader : Loader fast os base a s
  hash : Crypto.P256.PointLoad.ARM64.Readable s.mem (messageBuffer s)
  output : Crypto.P256.PointLoad.ARM64.Writable s.mem (resultBuffer s)
  area : OutputArea (localBase s) (s.readReg64 .x2) 928
  pool : Clear (primePool base + 104#64) (s.readReg64 .x2)
  keyAligned : (s.readReg64 .x0).toNat % 8 = 0
  hashAligned : (s.readReg64 .x1).toNat % 8 = 0
  resultAligned : (s.readReg64 .x2).toNat % 8 = 0
  keySeparate : (input s).Disjoint (resultBuffer s)
  hashSeparate : (messageBuffer s).Disjoint (resultBuffer s)
  keyClear : (work (localBase s) 928).Disjoint (input s)
  hashClear : (work (localBase s) 928).Disjoint (messageBuffer s)

variable {fast os base a } {s t : State}

theorem Invocation.locals (c : Invocation fast os base a s) {p : BitVec 64}
    (valid : (⟨p,32⟩ : Region).Valid)
    (apart : (work (localBase s) 928).Disjoint ⟨p,32⟩) :
    ClearOfLocals p (localBase s) := by
  intro j
  have loc := c.area.space.slot 0 1000 (Nat.le_refl 1000)
  have hit := caller_region_contains_offset _ valid j.val j.isLt
  have far := caller_outside_delta _ loc.1 _ (fun h => apart _ ⟨loc.2 _ h,hit⟩)
  simpa only [slotAt,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using far

theorem Invocation.seed (c : Invocation fast os base a s) :
    SeedRead fast os base a (tested s) := by
  have f := c.front.entry
  have b := decision f
  refine ⟨c.loader.context c.front,?_,?_,b.live,?_,?_⟩
  · rw [f.pointers.key,b.stack]
    exact c.locals f.inputRead.valid c.keyClear
  · rw [f.pointers.hash,b.stack]
    exact c.locals c.hash.valid c.hashClear
  · rw [f.pointers.key]
    intro i
    apply (linked_grants c.front.replay).read
    exact Crypto.ARM64.Imported.caller_region_read _ _ f.inputRead.valid f.inputRead.read (8 * i.val) 8
      (by change 8 * i.val + 8 ≤ 32; omega)
  · rw [f.pointers.hash]
    intro i
    apply (linked_grants c.front.replay).read
    exact Crypto.ARM64.Imported.caller_region_read _ _ c.hash.valid c.hash.read (8 * i.val) 8
      (by change 8 * i.val + 8 ≤ 32; omega)

theorem Invocation.publish (c : Invocation fast os base a s) :
    PublishAccess (tested s) := by
  have f := c.front.entry
  refine ⟨?_,?_,?_⟩
  · rw [(decision f).stack,f.pointers.output]; exact c.area
  · rw [f.pool,f.pointers.output]; exact c.pool
  · rw [f.pointers.output]
    refine ⟨c.output.valid,?_⟩
    intro p hp
    rw [(linked_grants c.front.replay).write]
    exact c.output.write p hp

theorem Invocation.setup (c : Invocation fast os base a s) :
    SignerSetup fast os base a (tested s) := by
  refine ⟨c.seed,?_,c.loader.table c.front,c.loader.grants c.front,c.publish⟩
  rw [(decision c.front.entry).stack]
  exact c.loader.apart

theorem Invocation.paired (fpcr fp₂ : BitVec 32) {other} (c : Invocation fast os base a s) (d : Invocation fast os base other t)
    (same : PublicCall s t) :
    ∃ u v ev, SignPath fast os base a fpcr s ev u ∧ SignPath fast os base other fp₂ t ev v ∧ SignResult s u ∧ SignResult t v :=
  c.front.execute_pair fpcr fp₂ d.front c.setup d.setup same

theorem Invocation.run (fpcr : BitVec 32) (c : Invocation fast os base a s) :
    ∃ t ev, SignPath fast os base a fpcr s ev t ∧ SignResult s t := by
  have same : PublicCall s s := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,_,ev,p,_,q,_⟩ := c.paired fpcr fpcr c same
  exact ⟨t,ev,p,q⟩

end Crypto.Secp256k1.Sign.ARM64
