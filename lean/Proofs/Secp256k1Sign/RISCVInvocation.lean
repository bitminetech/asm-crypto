import Proofs.Secp256k1Sign.RISCVLoader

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
attribute [local irreducible] runOps observations advance loop reference tested framed expected
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.RISCV64 (Access)

def messageBuffer (s : CPU) : Region := ⟨(s.reg 11),32⟩
def resultBuffer (s : CPU) : Region := ⟨(s.reg 12),64⟩

structure Invocation (base : BitVec 64) (s : CPU) : Prop where
  front : Front base s
  loader : Loader base s
  hash : Crypto.P256.PointLoad.ARM64.Readable s.mem (messageBuffer s)
  output : Crypto.P256.PointLoad.ARM64.Writable s.mem (resultBuffer s)
  area : OutputArea (localBase s) (s.reg 12) 992
  pool : Clear (primePool base + 104#64) (s.reg 12)
  half : Clear (base + 0x25f8#64) (s.reg 12)
  keyAligned : (s.reg 10).toNat % 8 = 0
  hashAligned : (s.reg 11).toNat % 8 = 0
  resultAligned : (s.reg 12).toNat % 8 = 0
  keySeparate : (input s).Disjoint (resultBuffer s)
  hashSeparate : (messageBuffer s).Disjoint (resultBuffer s)
  keyClear : (work (localBase s) 992).Disjoint (input s)
  hashClear : (work (localBase s) 992).Disjoint (messageBuffer s)

variable {base } {s t : CPU}

theorem Invocation.locals (c : Invocation base s) {p : BitVec 64}
    (valid : (⟨p,32⟩ : Region).Valid)
    (apart : (work (localBase s) 992).Disjoint ⟨p,32⟩) :
    ClearOfLocals p (localBase s) := by
  intro j
  have loc := c.area.space.slot 0 1000 (Nat.le_refl 1000)
  have hit := caller_region_contains_offset _ valid j.val j.isLt
  have far := caller_outside_delta _ loc.1 _ (fun h => apart _ ⟨loc.2 _ h,hit⟩)
  simpa only [slotAt,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using far

theorem Invocation.seed (c : Invocation base s) :
    SeedRead base (tested s) := by
  have f := c.front.entry
  have b := decision f
  refine ⟨c.loader.context c.front,?_,?_,?_,?_⟩
  · rw [f.pointers.key,b.stack]
    exact c.locals f.keyRead.valid c.keyClear
  · rw [f.pointers.hash,b.stack]
    exact c.locals c.hash.valid c.hashClear
  · rw [f.pointers.key]
    intro i hi
    have read := f.keyRead.read _ (caller_region_contains_offset _ f.keyRead.valid i hi)
    have grant : (Access.read ((input s).base + BitVec.ofNat 64 i) .byte).permitted s.mem = true := by
      simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using read
    simpa [input,Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using c.front.replay.keeps_access _ grant
  · rw [f.pointers.hash]
    intro i hi
    have read := c.hash.read _ (caller_region_contains_offset _ c.hash.valid i hi)
    have grant : (Access.read ((messageBuffer s).base + BitVec.ofNat 64 i) .byte).permitted s.mem = true := by
      simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using read
    simpa [messageBuffer,Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using c.front.replay.keeps_access _ grant

theorem Invocation.publish (c : Invocation base s) :
    PublishAccess base (tested s) := by
  have f := c.front.entry
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [(decision f).stack,f.pointers.output]; exact c.area
  · rw [f.pool,f.pointers.output]; exact c.pool
  · rw [← c.loader.literal]
    apply same_limbs
    exact fun j => f.outside _ (c.loader.keepHalf j.val j.isLt)
  · rw [f.pointers.output]; exact c.half
  · rw [(decision f).stack]; exact c.loader.half
  · exact fun i => c.front.replay.keeps_access _ (c.loader.readHalf i)
  · rw [f.pointers.output]
    intro i
    have wr := c.output.write _ (caller_region_contains_offset _ c.output.valid i.val i.isLt)
    have grant : (Access.write ((resultBuffer s).base + BitVec.ofNat 64 i.val) .byte).permitted s.mem = true := by
      simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using wr
    simpa [resultBuffer,Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using c.front.replay.keeps_access _ grant

theorem Invocation.setup (c : Invocation base s) :
    SignerSetup base (tested s) := by
  refine ⟨c.seed,?_,c.loader.table c.front,c.loader.grants c.front,c.publish⟩
  rw [(decision c.front.entry).stack]
  exact c.loader.apart

theorem Invocation.paired (c : Invocation base s) (d : Invocation base t)
    (same : PublicCall s t) :
    ∃ u v ev, SignPath base s ev u ∧ SignPath base t ev v ∧ SignResult s u ∧ SignResult t v :=
  c.front.execute_pair d.front c.setup d.setup same

theorem Invocation.run (c : Invocation base s) :
    ∃ t ev, SignPath base s ev t ∧ SignResult s t := by
  have same : PublicCall s s := ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,_,ev,p,_,q,_⟩ := c.paired c same
  exact ⟨t,ev,p,q⟩

end Crypto.Secp256k1.Sign.RISCV64
