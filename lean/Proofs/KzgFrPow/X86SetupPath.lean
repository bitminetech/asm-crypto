import Proofs.KzgFrPow.X86InitialMemory
import Proofs.KzgFrPow.X86SetupGrants
import Proofs.KzgFrPow.X86Borrowed
import Proofs.KzgFrPow.WordLayout
import Proofs.KzgFrPow.Canonical

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrInverse.X86_64 (copies copies_one_effect)
open Crypto.Kzg.FrInverse (oneWords one_words_value encodeValue decodeValue encoded_canonical encode_decodeValue)
open Crypto.Kzg.FrMul (pack x86ModulusOffset)
open Crypto.Kzg.FrMul.X86_64 (poolRegion constantWord correctionConstants)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64 (byteView_read64)
open EthLib.Cryptography.Bls (Fr)

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem initialize_effect (s : Cpu) (live : s.ms = none) (copyLive : (oneCopyInput s).ms = none) :
    execute powerSetup s = initialized s := by
  unfold powerSetup
  simp only [execute_append, power_frame_effect s live]
  change step setBitIndex (execute copyOne (oneCopyInput s)) = _
  rw [show execute copyOne (oneCopyInput s) = oneCopied s from copies_one_effect _ copyLive]
  rfl

theorem Invocation.initialize {base : Val} (c : Invocation base) :
    LinkedReplay base c.borrowed.authority c.cpu (powEvents powerSetup c.cpu) (initialized c.cpu) := by
  have effect := initialize_effect c.cpu c.live c.setup_pointers.oneLive
  have active : (execute powerSetup c.cpu).ms = none := (congrArg Cpu.ms effect).trans c.setup_pointers.scanLive
  have trace := power_setup_path c.pc (c.code .power) c.power_authority c.borrowed.setup_grants active
  rwa [effect] at trace

def originalFr (s : Cpu) : Fr := decodeValue (readLimbs s.mem (inputArea s).base).value
def exponentAt (s : Cpu) : ExponentWords := .ofNat (readLimbs s.mem (exponentInput s).base).value

theorem exponent_at_word (s : Cpu) (i : Fin 4) :
    s.mem.readSize .q ((exponentInput s).base + BitVec.ofNat 64 (8 * i.val)) = (exponentAt s).word i.val := by
  rw [byteView_read64]
  have word := Crypto.Kzg.FrPow.value_limb (readLimbs s.mem (exponentInput s).base) i.val i.isLt
  fin_cases i <;> simpa [exponentAt, ExponentWords.ofNat, limbAt, Crypto.P256.ModAdd.X86_64.readLimbs] using word.symm

theorem Invocation.setup_values {base : Val} (c : Invocation base) :
    (readLimbs (initialized c.cpu).mem (accumulator (initialized c.cpu))).value = encodeValue Fr.one ∧
      (readLimbs (initialized c.cpu).mem (copyAddress (initialized c.cpu))).value = encodeValue (originalFr c.cpu) := by
  obtain ⟨_, acc, dst⟩ := c.initial_stack
  rw [acc, dst, c.initial_values.1, c.initial_values.2, originalFr]
  refine ⟨?_, (encode_decodeValue _ c.canonicalInput).symm⟩
  rw [one_words_value, Crypto.Kzg.FrInverse.encode_one]

theorem Invocation.memory_word_after_setup {base : Val} (c : Invocation base)
    (region : Region) (extent : region.Valid) (apart : (totalStack c.cpu).Disjoint region) (off : Nat)
    (fits : off + 8 ≤ region.bytes) :
    (initialized c.cpu).mem.readSize .q (region.base + BitVec.ofNat 64 off) =
      c.cpu.mem.readSize .q (region.base + BitVec.ofNat 64 off) :=
  read64_in_region region extent off fits (fun p h => c.initial_memory p (fun hit => apart p ⟨hit,h⟩))

theorem Invocation.initial_resources {base : Val} (c : Invocation base) :
    RoundResources base c.borrowed.authority (initialized c.cpu) (exponentAt c.cpu) := by
  let s := initialized c.cpu
  let a := c.borrowed.authority
  let permissions := c.borrowed
  have trace := c.initialize
  have position := c.setup_pointers
  have stack : roundStack s = Crypto.HMACSHA256.regionSlice (totalStack c.cpu) 0 144 := c.initial_stack.1
  have ptr : (⟨s.regs.get .rbp, 32⟩ : Region) = exponentInput c.cpu :=
    congrArg (fun p => (⟨p,32⟩ : Region)) position.scanExp
  have inside (p : Val) (h : (roundStack s).Contains p) := c.inside_stack 0 144 (by decide) p (stack ▸ h)
  have pool (off : Nat) (fits : off + 8 ≤ 40) :
      constantWord s (multiplyAddress base) off = constantWord c.cpu (multiplyAddress base) off := by
    have word := c.memory_word_after_setup (poolRegion (multiplyAddress base)) c.poolExtent c.stackPool off fits
    unfold constantWord poolRegion at *
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using word
  have poolSame : correctionConstants s (multiplyAddress base) = correctionConstants c.cpu (multiplyAddress base) := by
    simp only [correctionConstants, pool 0 (by decide), pool 8 (by decide), pool 16 (by decide), pool 24 (by decide)]
  have memory : RoundMemory base a s :=
    ⟨stack.symm ▸ c.slice_valid 0 144 (by decide), fun p h => permissions.stackRead p (inside p h),
      fun p h => permissions.stackWrite p (inside p h), c.poolExtent, fun p h => c.stackPool p ⟨inside p h.1,h.2⟩,
      permissions.poolRead, poolSame.symm ▸ c.modulusMatches, (pool 32 (by decide)).trans c.inverseMatches,
      c.setup_values.1.symm ▸ encoded_canonical Fr.one, c.setup_values.2.symm ▸ encoded_canonical (originalFr c.cpu)⟩
  refine ⟨position.scanLive, memory, trace.keeps_code c.power_authority (c.code .power), c.power_authority,
    trace.keeps_code c.product_authority c.product, c.product_authority, ptr.symm ▸ c.expExtent,
    ptr.symm ▸ permissions.expRead, fun p h => c.stackExp p ⟨inside p h.1,ptr ▸ h.2⟩, ?_⟩
  intro i
  change s.mem.readSize .q ((⟨s.regs.get .rbp, 32⟩ : Region).base + _) = _
  rw [ptr]
  exact (c.memory_word_after_setup (exponentInput c.cpu) c.expExtent c.stackExp (8 * i.val)
    (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)).trans (exponent_at_word c.cpu i)

end Crypto.Kzg.FrPow.X86_64
