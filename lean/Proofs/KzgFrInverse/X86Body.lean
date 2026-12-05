import Proofs.KzgFrInverse.X86PowerPrefix
import Proofs.KzgFrInverse.X86ScanPublic
import Proofs.KzgFrInverse.X86PublicLoop

noncomputable section

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrMul (x86ModulusOffset)
open Crypto.Kzg.FrMul.X86_64 (poolRegion constantWord correctionConstants)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def originalFr (s : Cpu) : Fr := decodeValue (readLimbs s.mem (inputArea s).base).value

theorem Invocation.initial_words {base : Val} (c : Invocation base) :
    (readLimbs (initialized c.cpu).mem (accumulator (initialized c.cpu))).value = encodeValue Fr.one ∧
      (readLimbs (initialized c.cpu).mem (copyAddress (initialized c.cpu))).value = encodeValue (originalFr c.cpu) := by
  refine ⟨?_, ?_⟩
  · rw [c.initial_stack.2.1, c.initial_values.1, one_words_value, encode_one]
  · rw [c.initial_stack.2.2, c.initial_values.2, originalFr, encode_decodeValue _ c.canonicalInput]

theorem Invocation.initial_word {base : Val} (c : Invocation base)
    (r : Region) (valid : r.Valid) (apart : (totalStack c.cpu).Disjoint r) (off : Nat) (fit : off + 8 ≤ r.bytes) :
    (initialized c.cpu).mem.readSize .q (r.base + BitVec.ofNat 64 off) =
      c.cpu.mem.readSize .q (r.base + BitVec.ofNat 64 off) :=
  read64_in_region r valid off fit (fun p inside => c.initial_memory p (fun hit => apart p ⟨hit, inside⟩))

set_option maxRecDepth 8192 in
theorem Invocation.initial_resources {base : Val} (c : Invocation base) :
    RoundResources base c.authority (initialized c.cpu) := by
  let s := initialized c.cpu
  have setup := c.setup_pointers
  have trace := c.power_prefix
  have stack : roundStack s = Crypto.HMACSHA256.regionSlice (totalStack c.cpu) 0 112 := c.initial_stack.1
  have input := c.initial_words
  have put (p : Val) (h : (roundStack s).Contains p) : (totalStack c.cpu).Contains p :=
    c.inside_stack 0 112 (by decide) p (stack ▸ h)
  have span : (roundStack s).Valid := stack.symm ▸ c.slice_valid 0 112 (by decide)
  have pool (off : Nat) (fit : off + 8 ≤ 40) : constantWord s (multiplyAddress base) off =
      constantWord c.cpu (multiplyAddress base) off := by
    unfold constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact c.initial_word (poolRegion (multiplyAddress base)) c.poolExtent c.stackPool off fit
  have regs : (⟨s.regs.get .rbp, 32⟩ : Region) = linkedExponent base :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) setup.scanExp
  have memory : RoundMemory base c.authority s := by
    refine ⟨span, fun p h => c.stackRead p (put p h), fun p h => c.stackWrite p (put p h),
      c.poolExtent, fun p h => c.stackPool p ⟨put p h.1, h.2⟩, c.poolRead, ?_, ?_,
      input.1.symm ▸ encoded_canonical Fr.one, input.2.symm ▸ encoded_canonical (originalFr c.cpu)⟩
    · unfold correctionConstants
      rw [pool 0 (by decide), pool 8 (by decide), pool 16 (by decide), pool 24 (by decide)]
      exact c.modulusMatches
    · exact (pool 32 (by decide)).trans c.inverseMatches
  refine ⟨setup.scanLive, memory, trace.keeps_code (c.codeAccess .power) (c.code .power), c.codeAccess .power,
    trace.keeps_code c.productAccess c.product, c.productAccess, regs.symm ▸ c.expExtent,
    regs.symm ▸ c.expRead, fun p h => c.stackExp p ⟨put p h.1, regs ▸ h.2⟩, ?_⟩
  intro i
  change s.mem.readSize .q (s.regs.get .rbp + BitVec.ofNat 64 (8 * i.val)) = _
  rw [show s.regs.get .rbp = _ from setup.scanExp]
  exact (c.initial_word _ c.expExtent c.stackExp (8 * i.val) (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)).trans (c.expMatch i)

def roundStart (s : Cpu) := afterScan (initialized s)
def bodyOutput (s : Cpu) := runRounds 255 (roundStart s)
def bodyEvents (s : Cpu) := scanEvents (initialized s) ++ loopEvents 255 (roundStart s)

structure BodyResult (base : Val) (auth : Authority) (s : Cpu) : Prop where
  trace : LinkedReplay base auth (initialized s) (bodyEvents s) (bodyOutput s)
  live : (bodyOutput s).ms = none
  frame : RoundFrame (initialized s) (bodyOutput s)
  pc : (bodyOutput s).rip = powerBase base + 0xe0#64
  stack : (bodyOutput s).regs.get .rsp = (accumulatorSlot s).base
  destination : (bodyOutput s).regs.get .rbx = (outputArea s).base
  value : (readLimbs (bodyOutput s).mem (accumulatorSlot s).base).value = encodeValue (Fr.inverse (originalFr s))

theorem Invocation.body {base : Val} (c : Invocation base) : BodyResult base c.authority c.cpu := by
  have args := c.setup_pointers
  obtain ⟨path, resources, pc, count, memory, keep⟩ := scan_path c.initial_resources args.scanPC args.scanIndex
  have stack := keep .rsp (by decide) (by decide) (by decide)
  have dst := keep .rbx (by decide) (by decide) (by decide)
  have input : (readLimbs (roundStart c.cpu).mem (copyAddress (roundStart c.cpu))).value = encodeValue (originalFr c.cpu) := by
    change (readLimbs (afterScan (initialized c.cpu)).mem (copyAddress (afterScan (initialized c.cpu)))).value = _
    rw [memory, show copyAddress (afterScan (initialized c.cpu)) = copyAddress (initialized c.cpu) from congrArg (· + 32#64) stack]
    exact c.initial_words.2
  have one : (readLimbs (roundStart c.cpu).mem (accumulator (roundStart c.cpu))).value = encodeValue Fr.one := by
    change (readLimbs (afterScan (initialized c.cpu)).mem (accumulator (afterScan (initialized c.cpu)))).value = _
    rw [memory, show accumulator (afterScan (initialized c.cpu)) = accumulator (initialized c.cpu) from stack]
    exact c.initial_words.1
  obtain ⟨ran, final, frame, position, stackEq, destEq, value⟩ := resources.power_result pc count (originalFr c.cpu) input one
  have sp := stackEq.trans (stack.trans args.scanSP)
  refine ⟨path.append ran, final.live, ?_, position, sp, destEq.trans (dst.trans args.scanDst), ?_⟩
  · have scanFrame : RoundFrame (initialized c.cpu) (roundStart c.cpu) :=
      fun p _ => congrArg (fun m : Mem => (Crypto.X86_64.byteView m).cells p) memory
    exact RoundFrame.trans scanFrame frame stack
  · exact (congrArg (fun p => (readLimbs (bodyOutput c.cpu).mem p).value) sp.symm).trans value

end Crypto.Kzg.FrInverse.X86_64
