import Proofs.BlsEthAggregatePubkeys.X86Linked
import Proofs.BlsEthAggregatePubkeys.X86Restore
import Proofs.BlsEthAggregatePubkeys.X86Args
import Proofs.BlsEthAggregatePubkeys.Agreement
import Proofs.BlsSkToPk.X86CompressShift
import Proofs.BlsSkToPk.X86ADXCompressShift
import Proofs.BlsSkToPk.X86Compress
import Proofs.BlsSkToPk.X86ADXCompress

namespace Crypto.BlsEthAggregatePubkeys.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Mul.Standard.X86_64 (clippedAuthority)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsAggregateKeys (Header)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def header (s : Cpu) := Header.read (byteView s.mem) (s.regs.get .rdi)
def list (s : Cpu) := (header s).keys (byteView s.mem)
def incoming (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩

def index : Bool → Val → Cpu → Cpu
  | false, b, s => BlsG1Compress.X86_64.affineEntry (BlsG1Compress.X86_64.skIndex (compressBase b) s)
  | true, b, s => BlsG1Compress.X86_64.ADX.affineEntry (BlsG1Compress.X86_64.ADX.skIndex (compressBase b) s)

def region (adx : Bool) (b : Val) (s : Cpu) (i : LinkedImage adx) : Region :=
  let f := family adx b (index adx b s)
  ⟨f.address i,byteLength (f.bytes i)⟩
def codeAt (adx : Bool) (b : Val) (s : Cpu) (p : Val) := ∃ i, (region adx b s i).Contains p

def constants : Bool → Val → Cpu → Val → Prop
  | false, b, s => BlsG1Compress.X86_64.constantsMember (compressBase b) (BlsG1Compress.X86_64.skIndex (compressBase b) s)
  | true, b, s => BlsG1Compress.X86_64.ADX.constantsMember (compressBase b) (BlsG1Compress.X86_64.ADX.skIndex (compressBase b) s)

def pool (adx : Bool) (b p : Val) :=
  (BlsAggregateKeys.X86_64.oneLiteral (aggregateBase b)).Contains p ∨
  BlsAggregateKeys.X86_64.addPool adx (BlsAggregateKeys.X86_64.addBase (aggregateBase b)) p ∨
  BlsKeyValidatePoint.X86_64.literalAt adx (BlsAggregateKeys.X86_64.validateBase (aggregateBase b)) p

def scopeAt (adx : Bool) (b : Val) (s : Cpu) : BorrowScope where
  shared p := codeAt adx b s p ∨ constants adx b s p ∨ (header s).region.Contains p ∨
    (incoming s).Contains p ∨ pool adx b p
  exclusive p := (layoutAt s).area.Contains p ∨ (output s).Contains p

def authority (adx : Bool) (b : Val) (s : Cpu) (outer : Authority) :=
  clippedAuthority outer (scopeAt adx b s) (codeAt adx b s)

def Compression : Bool → Val → Cpu → Authority → Prop
  | false => BlsG1Compress.X86_64.SkData
  | true => BlsG1Compress.X86_64.ADX.SkData

structure Resources (adx : Bool) (base : Val) (a : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  good : (layoutAt s).Good
  align : (s.regs.get .rsp).toNat % 16 = 8
  validImages : ∀ i, (region adx base s i).Valid
  code : loaded instructions base s
  rights : CodeAuthority instructions base a
  aggregateTarget : canonical (aggregateBase base) = true
  aggregate : BlsAggregateKeys.X86_64.Resources adx (aggregateBase base) (launch base s) a
  addition : BlsAggregateKeys.X86_64.AdditionImage adx (BlsAggregateKeys.X86_64.addBase (aggregateBase base)) (launch base s)
  compression : Compression adx (compressBase base) s a
  compressTarget : canonical (compressBase base) = true
  inputValid : (header s).Valid
  validOutput : (output s).Valid
  alignOutput : (output s).base.toNat % 8 = 0
  stackAway : ∀ p, (layoutAt s).area.Contains p → ¬(scopeAt adx base s).shared p
  outputAway : ∀ p, (output s).Contains p → ¬((scopeAt adx base s).shared p ∨ (layoutAt s).area.Contains p)
  readOutput : ∀ p, (output s).Contains p → canonical p = true ∧ a.readable p
  writeOutput : ∀ p, (output s).Contains p → canonical p = true ∧ a.writable p
  stackRead : ∀ p, (layoutAt s).area.Contains p → canonical p = true ∧ a.readable p
  stackWrite : ∀ p, (layoutAt s).area.Contains p → canonical p = true ∧ a.writable p
  linkValid : (incoming s).Valid
  linkRead : ∀ p, (incoming s).Contains p → canonical p = true ∧ a.readable p
  returnPC : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

end Crypto.BlsEthAggregatePubkeys.X86_64
