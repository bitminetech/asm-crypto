import Proofs.Secp256k1Sign.X86Loader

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
attribute [local irreducible] runOps parentTrace advance loop reference tested framed expected
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

def messageBuffer (s : Cpu) : Region := ⟨(s.regs.get .rsi),32⟩
def resultBuffer (s : Cpu) : Region := ⟨(s.regs.get .rdx),64⟩

structure Invocation (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) : Prop where
  front : Front fast os base a s
  loader : Loader fast os base a s
  hash : Crypto.P256.PointLoad.X86_64.Readable a (messageBuffer s)
  output : Crypto.P256.PointLoad.X86_64.Writable a (resultBuffer s)
  area : OutputArea (localBase s) (s.regs.get .rdx) 920
  pool : Clear (primePool base + 104#64) (s.regs.get .rdx)
  keyAligned : (s.regs.get .rdi).toNat % 8 = 0
  hashAligned : (s.regs.get .rsi).toNat % 8 = 0
  resultAligned : (s.regs.get .rdx).toNat % 8 = 0
  keySeparate : (input s).Disjoint (resultBuffer s)
  hashSeparate : (messageBuffer s).Disjoint (resultBuffer s)
  keyClear : (work (localBase s) 920).Disjoint (input s)
  hashClear : (work (localBase s) 920).Disjoint (messageBuffer s)

variable {fast os base a } {s t : Cpu}

theorem Invocation.locals (c : Invocation fast os base a s) {p : BitVec 64}
    (valid : (⟨p,32⟩ : Region).Valid)
    (apart : (work (localBase s) 920).Disjoint ⟨p,32⟩) :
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
    exact Crypto.P256.PointLoad.X86_64.permits_read f.inputRead (8 * i.val) 8
      (by change 8 * i.val + 8 ≤ 32; omega)
  · rw [f.pointers.hash]
    intro i
    exact Crypto.P256.PointLoad.X86_64.permits_read c.hash (8 * i.val) 8
      (by change 8 * i.val + 8 ≤ 32; omega)

theorem Invocation.publish (c : Invocation fast os base a s) :
    PublishAccess base a (tested s) := by
  have f := c.front.entry
  refine ⟨?_,?_,?_,?_,f.rejectTarget⟩
  · rw [(decision f).stack,f.pointers.output]; exact c.area
  · rw [f.pool,f.pointers.output]; exact c.pool
  · rw [f.pointers.output]
    intro i
    exact Crypto.P256.PointLoad.X86_64.permits_write c.output (8 * i.val) 8
      (by change 8 * i.val + 8 ≤ 64; omega)
  · rw [f.pointers.output]
    intro i
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact Crypto.P256.PointLoad.X86_64.permits_write c.output (32 + 8 * i.val) 8
      (by change 32 + 8 * i.val + 8 ≤ 64; omega)

theorem Invocation.setup (c : Invocation fast os base a s) :
    SignerSetup fast os base a (tested s) := by
  refine ⟨c.seed,?_,c.loader.table c.front,c.loader.grants c.front,c.publish,c.loader.exitTarget,c.loader.retry⟩
  rw [(decision c.front.entry).stack]
  exact c.loader.apart

theorem Invocation.paired {other} (c : Invocation fast os base a s) (d : Invocation fast os base other t)
    (same : PublicCall s t) :
    ∃ u v ev, SignPath fast os base a s ev u ∧ SignPath fast os base other t ev v ∧ SignResult s u ∧ SignResult t v :=
  c.front.execute_pair d.front c.setup d.setup same

theorem Invocation.run (c : Invocation fast os base a s) :
    ∃ t ev, SignPath fast os base a s ev t ∧ SignResult s t := by
  have same : PublicCall s s := ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,_,ev,p,_,q,_⟩ := c.paired c same
  exact ⟨t,ev,p,q⟩

end Crypto.Secp256k1.Sign.X86_64
